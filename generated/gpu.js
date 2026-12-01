// Copyright (c) 2026 Paul Butcher. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
// Generated from Inkproof.Gpu.specs. Do not edit.

class Reader {
  constructor(bytes) {
    this.v = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
    this.p = 0;
  }
  u8() { return this.v.getUint8(this.p++); }
  u32() { const n = this.v.getUint32(this.p, true); this.p += 4; return n; }
  words() {
    const n = this.u32();
    const w = new Uint32Array(n);
    for (let i = 0; i < n; i++) w[i] = this.u32();
    return w;
  }
  done() { return this.p === this.v.byteLength; }
}

const VERTEX_SOURCE = "#version 300 es\n// Copyright (c) 2026 Paul Butcher. All rights reserved.\n// Released under Apache 2.0 license as described in the file LICENSE.\n// Generated from Inkproof.Gpu.Shader. Do not edit.\nprecision highp float;\nin vec2 a_position;\nin vec2 a_dir;\nin vec2 a_corner;\nuniform vec2 u_slope;\nuniform vec2 u_offset;\nuniform float u_size;\nuniform vec4 u_view;\nout vec2 v_pos;\nvoid main() {\n  vec2 p = ((a_position * u_slope) + u_offset);\n  vec2 d = ((a_dir * u_slope) * vec2(u_view.x, u_view.y));\n  float r = inversesqrt(((d.x * d.x) + (d.y * d.y)));\n  vec2 t = (d * r);\n  vec2 n = vec2((0.0 - t.y), t.x);\n  vec2 o = (((t * a_corner.x) + (n * a_corner.y)) * u_size);\n  gl_Position = vec4((p.x + (o.x * u_view.z)), (p.y + (o.y * u_view.w)), 0.0, 1.0);\n  v_pos = a_position;\n}\n";
const FRAGMENT_SOURCE = "#version 300 es\n// Copyright (c) 2026 Paul Butcher. All rights reserved.\n// Released under Apache 2.0 license as described in the file LICENSE.\n// Generated from Inkproof.Gpu.Shader. Do not edit.\nprecision highp float;\nin vec2 v_pos;\nuniform vec4 u_colour;\nuniform vec2 u_axis;\nuniform vec4 u_start;\nuniform vec4 u_inv;\nuniform vec4 u_delta0;\nuniform vec4 u_delta1;\nuniform vec4 u_delta2;\nuniform vec4 u_delta3;\nout vec4 o_colour;\nvoid main() {\n  float t = ((v_pos.x * u_axis.x) + (v_pos.y * u_axis.y));\n  float w0 = clamp(((t - u_start.x) * u_inv.x), 0.0, 1.0);\n  float w1 = clamp(((t - u_start.y) * u_inv.y), 0.0, 1.0);\n  float w2 = clamp(((t - u_start.z) * u_inv.z), 0.0, 1.0);\n  float w3 = clamp(((t - u_start.w) * u_inv.w), 0.0, 1.0);\n  vec4 c = ((((u_colour + (u_delta0 * w0)) + (u_delta1 * w1)) + (u_delta2 * w2)) + (u_delta3 * w3));\n  o_colour = vec4((c.x * c.w), (c.y * c.w), (c.z * c.w), c.w);\n}\n";
const UNIFORM_NAMES = ["u_slope", "u_offset", "u_size", "u_view", "u_colour", "u_axis", "u_start", "u_inv", "u_delta0", "u_delta1", "u_delta2", "u_delta3"];

function compile(gl, type, source) {
  const shader = gl.createShader(type);
  gl.shaderSource(shader, source);
  gl.compileShader(shader);
  if (!gl.getShaderParameter(shader, gl.COMPILE_STATUS)) throw new Error(gl.getShaderInfoLog(shader));
  return shader;
}

function buildProgram(gl) {
  const program = gl.createProgram();
  const shaders = [compile(gl, gl.VERTEX_SHADER, VERTEX_SOURCE), compile(gl, gl.FRAGMENT_SHADER, FRAGMENT_SOURCE)];
  for (const shader of shaders) gl.attachShader(program, shader);
  gl.bindAttribLocation(program, 0, "a_position");
  gl.bindAttribLocation(program, 1, "a_dir");
  gl.bindAttribLocation(program, 2, "a_corner");
  gl.linkProgram(program);
  const linked = gl.getProgramParameter(program, gl.LINK_STATUS);
  for (const shader of shaders) gl.deleteShader(shader);
  if (!linked) {
    const log = gl.getProgramInfoLog(program);
    gl.deleteProgram(program);
    throw new Error(log);
  }
  return { program, uniforms: UNIFORM_NAMES.map(n => gl.getUniformLocation(program, n)) };
}

function decodeCommand(r) {
  switch (r.u8()) {
    case 0: return { op: 0, name: "createBuffer", args: [r.u32()] };
    case 1: return { op: 1, name: "bufferData", args: [r.u32(), r.words()] };
    case 2: return { op: 2, name: "deleteBuffer", args: [r.u32()] };
    case 3: return { op: 3, name: "useProgram", args: [r.u32()] };
    case 4: return { op: 4, name: "uniform", args: [r.u32(), r.words()] };
    case 5: return { op: 5, name: "draw", args: [r.u32(), r.u32(), r.u32()] };
    case 6: return { op: 6, name: "clear", args: [r.u32()] };
    case 7: return { op: 7, name: "createProgram", args: [r.u32()] };
    case 8: return { op: 8, name: "scissor", args: [r.words()] };
    default: throw new Error("unknown command");
  }
}

export function decode(bytes) {
  const r = new Reader(bytes);
  const n = r.u32();
  const cmds = [];
  for (let i = 0; i < n; i++) cmds.push(decodeCommand(r));
  if (!r.done()) throw new Error("trailing bytes");
  return cmds;
}

export function newState() {
  return { buffers: new Map(), programs: new Map(), current: null };
}

export function releaseState(gl, s) {
  if (s.current) gl.useProgram(null);
  for (const b of s.buffers.values()) gl.deleteBuffer(b);
  for (const p of s.programs.values()) gl.deleteProgram(p.program);
  s.buffers.clear();
  s.programs.clear();
  s.current = null;
}

function describeFailure(gl, index, name, e) {
  const codes = [];
  let lost = "unknown";
  try {
    for (let i = 0; i < 8; i++) {
      const c = gl.getError();
      if (c === gl.NO_ERROR) break;
      codes.push(c);
    }
    lost = gl.isContextLost();
  } catch (_) {}
  const reason = e && e.message ? e.message : String(e);
  return new Error(`command ${index} (${name}) failed: ${reason || "no reason given"}; gl errors: [${codes.join(", ")}]; context lost: ${lost}`, { cause: e });
}

export function run(gl, s, bytes) {
  const cmds = decode(bytes);
  let index = 0;
  try {
    for (; index < cmds.length; index++) {
      const { op, args: a } = cmds[index];
      switch (op) {
    case 0: {
      s.buffers.set(a[0], gl.createBuffer());
      break;
    }
    case 1: {
      gl.bindBuffer(gl.ARRAY_BUFFER, s.buffers.get(a[0]));
      gl.bufferData(gl.ARRAY_BUFFER, a[1], gl.STATIC_DRAW);
      break;
    }
    case 2: {
      gl.deleteBuffer(s.buffers.get(a[0]));
      s.buffers.delete(a[0]);
      break;
    }
    case 3: {
      s.current = s.programs.get(a[0]);
      gl.useProgram(s.current.program);
      gl.enable(gl.BLEND);
      gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA);
      break;
    }
    case 4: {
      const w = new Float32Array(a[1].buffer);
      gl["uniform" + w.length + "fv"](s.current.uniforms[a[0]], w);
      break;
    }
    case 5: {
      gl.bindBuffer(gl.ARRAY_BUFFER, s.buffers.get(a[0]));
      const n = a[2] / 2;
      for (let i = 0; i < n; i++) {
        gl.enableVertexAttribArray(i);
        gl.vertexAttribPointer(i, 2, gl.FLOAT, false, 4 * a[2], 8 * i);
      }
      if (n <= 1) { gl.disableVertexAttribArray(1); gl.vertexAttrib2f(1, 1, 0); }
      if (n <= 2) { gl.disableVertexAttribArray(2); gl.vertexAttrib2f(2, 0, 0); }
      gl.drawArrays(gl.TRIANGLES, 0, a[1]);
      break;
    }
    case 6: {
      const ca = (a[0] & 255) / 255;
      gl.clearColor((a[0] >>> 24) / 255 * ca, ((a[0] >>> 16) & 255) / 255 * ca,
        ((a[0] >>> 8) & 255) / 255 * ca, ca);
      gl.clear(gl.COLOR_BUFFER_BIT);
      break;
    }
    case 7: {
      s.programs.set(a[0], buildProgram(gl));
      break;
    }
    case 8: {
      const w = new Int32Array(a[0].buffer);
      if (w.length === 4) { gl.enable(gl.SCISSOR_TEST); gl.scissor(w[0], w[1], w[2], w[3]); }
      else { gl.disable(gl.SCISSOR_TEST); }
      break;
    }
      }
    }
  } catch (e) {
    throw describeFailure(gl, index, cmds[index].name, e);
  }
}
