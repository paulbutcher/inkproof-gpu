# Inkproof.Gpu

GPU command lists for Inkproof charts: the command set and its binary encoding, a small shader language that prints GLSL, and a generated JavaScript decoder and interpreter that runs a command list on WebGL2. The command set and the shaders are defined once, in Lean, and everything else is generated from them. Released under the Apache 2.0 license; see `LICENSE`.

## What it does

- Describe the GPU command set, backend-neutrally, and encode and decode command lists to a binary buffer: `specs`, `Cmd`, `Op`, `encode`, `decode`.
- Run a command list on WebGL2 in the browser: the generated JavaScript decoder and interpreter in `generated/gpu.js`, printed by `js` (regenerate with `lake exe gen generated`). Free what a run left on the GL context with `releaseState(gl, state)`.
- Model what a command list does to buffers, uniforms and draws, to state theorems about it: `Gpu`, `Gpu.run`, `Gpu.step`.
- Turn a view's tiles of Scene display-list commands into GPU ops, caching vertex buffers by content so pan and zoom upload nothing: `compile`, `compileCmds`, `Cache`, `Tile`, `frameDraws`.
- Tessellate Scene commands (rectangles, text boxes, markers, strips, areas, envelopes) into triangles, and into Float32 vertex words relative to a tile origin: `triangles`, `tessellate`, `triWords`, `vertexWords`; or into vertices whose strip width and marker radius the vertex shader applies in pixels: `tessellateStroke`, `strokeVertices`, `strokeSize`. A circle marker is a polygon about the circle whose side count follows its radius (`discTriangles`, `discVertices`). A strip's two ends are half octagons from `capVertices`, sharing their edge with the strip's rectangle, so a translucent stroke is not drawn twice at its ends; interior values keep a whole octagon (`stripVerticesFrom`).
- Compute per-draw state: colour words, gradient uniforms, and the scissor rectangle for a clip: `colourWords`, `clipRect`, `Tile.stateOf`.
- Draw a gradient shading, for fills and strokes: a `Scene.Shading.gradient` along x or y with up to five stops is drawn with its colour interpolated between the stops across the shape (`shadingState`, `Gradient.ofStops`), a `Scene.Shading.steps` with up to five stops is drawn with each stop's colour holding until the next stop, where it changes at once (`Gradient.ofSteps`), and a flat shading as before. A gradient with more stops, or stops that descend, is not drawn. `evalStops_close` states how the shader's blend relates to `Shading.at`.
- Draw a chart in device pixels from the top left of a target, with a scissor that flips y, and build the commands of a whole frame, setup and clear included: `pixelTile`, `pixelScissor`, `pixelBox`, `frame`, `frameSetup`; get a fresh frame's wire bytes in one call with `frameBytes`; for exact strokes (a strip as wide as twice its half width, round ends) use `strokeFrame` and `strokeFrameBytes`, whose conservative counterparts draw strips wider.
- Cut a display list into one layer per `Command.layer` number, lowest first, to draw with the layered frames above: `Layer.cut` (and `Layer.strokeCut` with `tessellateStroke`); `Layer.cut_draws` and `Layer.cut_viewDraws` state that the pieces drawn in order paint what the whole list paints, in pixels and under a view.
- Cut several display lists by layer together, so layers line up across lists (a base list and the pieces a legend hides): `Layer.cutMany` (and `Layer.strokeCutMany`) gives, for each `Command.layer` number on any list, ascending, one `Layer` per list (empty where a list has none); drawn flattened in order they paint the lists concatenated (`Layer.cutMany_draws`, `Layer.cutMany_viewDraws`), and for one list they are `Layer.cut`'s layers (`Layer.cutMany_single`).
- Show and hide whole series without tessellating or re-uploading the others: `Layer.stroke` (or `Layer.build`) tessellates a display list once, and `strokeLayersFrame` (pixels) and `viewLayersFrame` (under a view, with an overlay in device pixels) draw the layers given, in order, keeping the `held` ones resident; `viewLayersFrame_cached` states that a frame of drawn or held layers uploads nothing, and `strokeLayers_draws` and `viewLayers_draws` that layers draw as their concatenated display list does. `strokeLayersBytes` and `viewLayersBytes` do the same and return the frame's bytes, replaying the recorded draws of a layer drawn before, so showing or hiding a layer costs time in the number of layers, not their commands (`strokeLayersOps_draws`, `viewLayersOps_draws`).
- Hold the vertex words of a command as little-endian bytes, four to a word, so that hundreds of retained layers fit a browser's memory: `Words`, with `Words.ofList` and `Words.toList` inverse to each other (`Words.toList_ofList`, `Words.ofList_toList`); `Layer.words`, `Tile.words`, `Entry.words` and `Op.upload` hold them, and `Piece.joinWith` writes a retained frame onto one array.
- Zoom or pan a chart without re-uploading: draw a display list compiled once in data coordinates under a view's visible x and y ranges, filling a plot rectangle of the target: `View`, `viewTile`, `viewFrame`, `viewFrameBytes`; `viewFrame_cached` states that a frame under another view uploads nothing.
- Draw a zooming chart's axes and gridlines in pixels beside its data in one frame: `viewOverlayFrame` (and `viewOverlayFrameBytes`) takes the data list and an overlay list in device pixels; `viewOverlayFrame_cached` and `viewOverlayFrame_data_cached` state that zooming uploads nothing for the data.
- Draw strips and markers of a zooming chart at a constant size in pixels, with no new upload per view: `viewFrame` with `tessellateStroke` (which `viewFrameBytes` uses) takes a strip's half width and a marker's radius in pixels; `viewFrame_stroke_cached` states that nothing is uploaded under another view.
- Write shaders in a small Float32 language, evaluate them, and print GLSL ES 3.00: `Shader.Shader`, `Shader.Shader.run`, `Shader.Shader.glsl`, `Shader.Shader.WellTyped`. A reciprocal square root is `Shader.Expr.rsqrt` and a clamp to 0 to 1 is `Shader.Expr.sat`.
- Draw translucent commands: the fragment shader outputs colour premultiplied by alpha and `useProgram` enables source-over blending, so overlapping translucent shapes mix and opaque ones draw as before.
- Get the renderer's shaders and their uniform names: `vertexShader`, `fragmentShader`, `uniformNames` (printed to `generated/vertex.glsl` and `generated/fragment.glsl`).
- Rely on proofs that tessellation covers what Scene's raster model draws, that decoding inverts encoding, and that vertex placement is within half a pixel: see `Inkproof/Gpu/Proofs/`.

## Using it

Require it at the latest release tag (see `CHANGELOG.md`) in your `lakefile.lean`, replacing `vX.Y.Z`:

```lean
require «inkproof-gpu» from git "https://github.com/paulbutcher/inkproof-gpu" @ "vX.Y.Z"
```

`DESIGN.md` describes the wire format, compilation, tessellation and the shader language, and what is not proved.
