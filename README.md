# PythonSlowSmashTerminal

**Web version:** https://slowsmash-three.sudarshantechlabs.com

![License: MIT](https://img.shields.io/badge/license-MIT-green) ![Python 3](https://img.shields.io/badge/python-3-blue) ![Terminal](https://img.shields.io/badge/platform-terminal-lightgrey)

> A drinking glass slides off a wooden table and breaks on a tiled kitchen floor in slow motion, drawn in the terminal with 24-bit colour upper half blocks (two square pixels per cell, the same renderer as [PythonShatterPaneTerminal](https://github.com/SUDARSHANCHAUDHARI/PythonShatterPaneTerminal)).

PythonSlowSmashTerminal is the terminal version of the ThreeJS Slow Smash. A tumbler slides to the edge of a table, tips over and falls. Just before it hits the floor the clip drops into slow motion, and the glass bursts into jagged pieces, small chips and glass dust. Moving the mouse left and right scrubs through the moment. The whole drop is the page's own simulation, run once at 240 steps a second and recorded at 120 frames a second, so playback and scrubbing only read the recording and always show the same break. It is a single Python file with no dependencies, for anyone who likes slow-motion breakage videos and wants one in a terminal window.

## Overview

`slowsmash.py` runs the same scene logic as the three.js page, ported line for line from its twin, [ThreeJSSlowSmash](https://github.com/SUDARSHANCHAUDHARI/ThreeJSSlowSmash): the glass and its cut (`ro`, `ri`, `wallPiece`, `makePieces`, lines 187-304), the physics (`contact`, `stepBody`, `simulate`, lines 306-497), the camera path (`buildCameraPath`, `placeCamera`, lines 677-702) and playback (`showFrame`, `setTime`, `scrubbed`, `frame`, lines 704-831). The three.js r170 math they use, with the same operation order: `Vector3.applyQuaternion`, `crossVectors`, `divideScalar`, `normalize`, `Quaternion.setFromAxisAngle`, `setFromEuler`, `multiplyQuaternions`/`premultiply`, `normalize` and `slerp`, and `MathUtils.clamp`. The seeded rand is the one in the page's `checks/sim-check.mjs` (s = s x 16807 mod 2^31 - 1). Pinned math. Both sides call fdlibm's sin, cos, exp and atan2 (`js_sin`, `js_cos`, `js_exp`, `js_atan2` in Python; the twin installs the same functions into `Math`). The reason: V8 and CPython's libm round differently in the last bit, and the floor contacts are chaotic. With the native functions the twin's recordings drift up to 1 m apart.

Each terminal cell is an upper half block `▀` with its own top and bottom colour, so every cell holds two square pixels and the frame reads as a small picture rather than letters. The room light is the page's own HDR, decoded in pure Python, box-filtered to 128 x 64 (RGBE) and baked into the file. The floor, wall and table photos are baked too, shrunk to 128 x 128, 64 x 64 and 128 x 64. The whole file is about 190 KB.

## Features

- A real-sized tumbler: 10.5 cm tall, 3.1 cm base radius, 3.7 cm rim radius, 2.2 mm walls and a 7 mm base (line 190). Its centre of mass is 3.6 cm above the bottom (line 193).
- The cut: 7 to 9 sectors of jagged wall pieces, a solid base and 36 thin chips (lines 236-304). Over 1,000 seeds a drop has 9 to 21 large pieces (base included), most often 13 to 16. Plus 260 dust specks (line 378).
- Physics: gravity 9.8 m/s^2, table top at 0.76 m (line 310). 240 steps a second, recorded every second step (line 311). The glass slides at 0.55 m/s to the edge, tips over at 7 rad/s and falls (line 377). Angular damping e^(-3 dt), sideways damping e^(-1.2 dt) (lines 370-371). Spin capped at 0.6 of half a turn per recorded frame, 226 rad/s (line 323).
- Defaults: slow motion 0.10x, force 1, bounce 0.3 (line 644). Buttons 0.04x, 0.10x and 0.25x (lines 150-152). Sliders: force 0.3..2 and bounce 0..0.6, both in steps of 0.05 (lines 155-156).
- Timing: every drop leaves the table edge at 0.221 s, hits the floor at 0.604 s and is recorded for 3.192 s. Playback runs at real speed until 0.12 s before the impact, then at the slow-motion rate (line 734). At the end it holds 1.5 s and starts again (line 823). A scrub or a key pauses it for 2.5 s (line 816).
- Camera: 32 degree vertical field of view, near plane 0.01 m (line 532). It follows the glass down from low and to the side and settles 3 cm over the impact point, never lower than 5 cm (lines 677-702).
- Tone mapping: ACES filmic at exposure 1.0 (lines 181-182).
- Sun: from (-2.5, 2.2, 1.8), 35.5 degrees up, colour 0xffebc3, intensity 1.6 (lines 536-537). Its shadow camera is 3 x 3 m (lines 540-541). Only the table casts shadows, as in the page.
- Materials: the tiled floor, 8 x 8 m, 1.5 m per texture repeat, roughness 0.35 (lines 574-581). The stucco wall at z = -1.1 m, tinted 0xeee4d6 (lines 588-597). The table, a 1.2 x 0.035 x 0.8 m top on four 4.5 cm legs, wood tinted 0x9a7b62, roughness 0.75, 0.6 repeats (lines 602-615). Glass 0xf6fbf8, roughness 0.03, 4 mm thick, attenuation 0xd8efe6 over 0.25 m, clearcoat 1, envMapIntensity 1.6 (lines 619-623). Dust: white points 2.5 mm across, opacity 0.9 (line 638).
- Room: the 1k HDR (1024 x 512) `textures/blinds_1k.hdr.b64.txt`, Poly Haven "Blinds", CC0, turned 2.9653 rad (170 degrees) about the vertical (lines 504-521).
- Status lines: real time or slow motion, the time from the impact, large pieces and chips, force, bounce, then the clip time, fps, half width and paused.
- Follows the terminal size and rebuilds its tables on resize, down to a 40 × 16 minimum. The frame loop is capped at 30 fps. Below 12 fps it traces at half width, and goes back above 22 fps.
- A snapshot mode (`--at`) that prints one plain-text frame and exits, with the size settable through `COLUMNS` and `LINES`.

## Usage

```sh
git clone https://github.com/SUDARSHANCHAUDHARI/PythonSlowSmashTerminal.git
cd PythonSlowSmashTerminal
python3 slowsmash.py
```

The picture fills the terminal and follows it when you resize the window. Quit with `Q`, `Esc` or `Ctrl-C`; the terminal is restored on the way out. Tip: shrink the terminal font (`Cmd -`) for more detail.

## Keys

- move or click the mouse left and right: scrub through the clip (the wheel is ignored)
- `Right` / `Left`: step 1/120 s forward or back; with `Shift`, 10/120 s
- `Space`: pause / play
- `N`: new drop, cut differently, with the force and bounce set now
- `S` / `Shift+S`: slow motion 0.04x → 0.10x → 0.25x, forward or back
- `F` / `f`: force +/- 0.05, kept in 0.3..2, used at the next drop
- `B` / `b`: bounce +/- 0.05, kept in 0..0.6, used at the next drop
- `Q` or `Esc`: quit

## Options

- `--speed 0.04|0.1|0.25` (default 0.1), `--force F` (0.3..2, default 1), `--bounce B` (0..0.6, default 0.3): the panel. `--reduced-motion` plays at real speed, as the page does with `prefers-reduced-motion`.
- `--seed N`: seeds the cut and the break with the Lehmer rand below, for a repeatable run. Without it the live program uses `random.random` (the page uses `Math.random`).
- `--at T` makes one drop (seed 1 unless `--seed`), puts the clip at T seconds and prints one plain-text frame: 2 status lines plus the picture as an ASCII ramp, no escape codes. Repeatable.
  ```sh
  python3 slowsmash.py --at 0.65
  ```
- The frame size follows the terminal. Set `COLUMNS` and `LINES` to pick a size, for example `COLUMNS=120 LINES=40 python3 slowsmash.py --at 0.65`. The smallest size is 40 × 16.
- `--selftest`, `--selftest-control`, `--dump-pieces`, `--dump-sim`, `--dump-play` (JSON lines for the twin).
- Hidden: `--bench N`, `--bake-room HDR_B64` and `--bake-textures DIR` (regenerate the embedded room and texture data from the page's files).

## Requirements

- Python 3, standard library only. Nothing to install.
- A terminal with truecolor (24-bit) support, such as iTerm2, Kitty, WezTerm, Ghostty or Windows Terminal.
- The keys and mouse need a POSIX terminal (macOS or Linux). Elsewhere the clip plays without them.

## How It Works

- **Scene logic.** The page's `wallPiece`, `makePieces`, `contact`, `stepBody`, `simulate`, `buildCameraPath`, `placeCamera`, `showFrame` and `frame` are ported line for line, with every `Math.random` call in the page's order, and the recording kept in 32-bit floats like the page's `Float32Array`. `checks/js-twin.mjs` runs the page's own functions next to them and compares the cut, three recordings and three scripted playbacks: they match to the last bit.
- **Pinned maths.** The floor contacts are chaotic: with each side's own `sin` and `exp` the first recording differs beyond 1e-9 from 1.2 s in, and pieces end up 1 m apart. So both sides use the same fdlibm `sin`, `cos`, `exp` and `atan2`, and the twin installs them into the page's `Math`. The page itself is unchanged.
- **Room.** The floor, wall and table are traced per pixel against the camera and lit by the room's diffuse light and the sun; the floor also reflects the blurred room. The opaque picture is kept while the camera holds still. The normal and bump maps are not reproduced; the roughness maps are reduced to their mean.
- **Glass.** The tumbler and its pieces are ray traced as the page's surfaces: cones for the outer and inner wall, discs for the bottom, base top and rim, and each wall piece's jagged outline. Like three.js drawing a double-sided transmissive mesh, each pixel keeps its nearest back-facing and front-facing glass surface. Each one passes on what is behind it times the glass colour and its attenuation times (1 - Fresnel), plus the room reflected in the base and clearcoat layers, then ACES. There is no refraction offset. The chips are a pixel or two here and are blended by their covered area. The dust specks use the page's size attenuation.
- **Shadows.** Only the table casts shadows, as in the page: its boxes are projected along the sun onto the floor and the wall and filled into 2 mm grids.
- **Speed.** At 120 × 40 on an M4 Pro, uncapped: about 57 fps while the glass slides and falls, 45 fps through the break in slow motion and 60 fps once the pieces rest. Start-up takes about 0.1 s for the room and 0.47 s per drop (cut, simulation, camera path). The live program is capped at 30 fps.

## Checks

```sh
python3 -B slowsmash.py --selftest            # exit 0, about 5 s
python3 -B slowsmash.py --selftest-control    # exit 1
node checks/js-twin.mjs                    # exit 0, about 5 s
node checks/js-twin.mjs --control          # exit 1
```

`checks/js-twin.mjs` needs the twin checked out at `../../ThreeJS/ThreeJSSlowSmash` and Node 18 or newer.

## Tech Stack

- **Language**: Python 3, standard library only — no `pip install`, no `requirements.txt`
- **Rendering**: 24-bit ANSI escape codes, one upper half block `▀` per cell with separate top and bottom colours
- **Input**: `termios` and `tty` for cbreak-mode keys and SGR mouse reports, both optional — without them (Windows) the clip plays without keys
- **Maths**: a jagged lathe-glass cut, rigid-body floor contacts with friction and restitution, quaternions, fdlibm `sin`/`cos`/`exp`/`atan2`, ray-cone intersection, ACES tone mapping, ported or matched to the three.js twin
- **Build**: none

## License

MIT © 2026 Sudarshan Kishor Chaudhari (SudarshanTechLabs) — see [LICENSE](LICENSE).

---

## About

I'm Sudarshan Kishor Chaudhari, a Senior Quality Engineer, Test Automation specialist, and AI systems builder based in Bangkok, Thailand.

I have 13+ years of experience in software quality engineering, working across SaaS, fintech, gaming, web, mobile, cloud, and digital signage platforms. My background combines hands-on test automation with QA leadership, test strategy, CI/CD, release quality, production investigation, and cross-platform validation.

Alongside my professional QA career, I run [SudarshanTechLabs](https://sudarshantechlabs.com/), my independent engineering and product lab where I design, build, test, and ship software across Android, web, AI, cybersecurity, developer tooling, and cross-platform applications.

### What I work on

- ⚙️ **Quality Engineering & Test Automation** — Playwright, Selenium, Cypress, Appium, API testing, automation frameworks, end-to-end testing, CI/CD, release gates, GitHub Actions, risk-based testing, and production validation
- 🤖 **AI Systems & Automation** — AI agents, multi-agent orchestration, MCP servers, AI-assisted QA, prompt tooling, developer workflows, automation systems, and Claude Code plugins
- 📱 **Mobile & Cross-Platform Applications** — Android applications built with Kotlin and Jetpack Compose, Google Play releases, automated build and publishing pipelines, and cross-platform development spanning iOS, web, Windows, and macOS
- 🌐 **Web Applications & Platforms** — Full-stack applications using Next.js, TypeScript, Firebase, Cloudflare, REST APIs, and modern web infrastructure
- 🛠️ **Developer Tooling & CLI Engineering** — Rust, Python, TypeScript, CLI utilities, multi-repository tooling, build automation, release tooling, and engineering productivity systems
- 🛡️ **Cybersecurity & Observability** — Threat detection, log analysis, security auditing, vulnerability assessment, monitoring, and security-focused developer tools
- 📺 **Digital Signage & Device Platforms** — Content validation, playback testing, device compatibility, production investigation, monitoring, and QA across diverse hardware and operating-system environments

My work sits at the intersection of quality engineering, automation, AI, and software development. I approach products with a QA mindset from the beginning: understanding failure modes, designing for testability, automating repetitive work, and building release confidence into the engineering process.

Through SudarshanTechLabs, I also build products and tools from idea to production, covering architecture, development, testing, CI/CD, automation, monitoring, and ongoing maintenance.

🌐 [sudarshantechlabs.com](https://sudarshantechlabs.com/) · 💼 [LinkedIn](https://linkedin.com/in/sudarshan-chaudhari) · 🐙 [GitHub](https://github.com/SUDARSHANCHAUDHARI) · ✉️ [sunny.sudarshan@gmail.com](mailto:sunny.sudarshan@gmail.com)
