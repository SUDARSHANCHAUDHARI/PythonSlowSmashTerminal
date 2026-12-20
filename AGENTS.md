# PythonSlowSmashTerminal Repository Instructions

## Scope

PythonSlowSmashTerminal is a single Python 3 script, `slowsmash.py`, that draws a drinking glass sliding off a wooden table and breaking on a tiled kitchen floor in slow motion. It uses 24-bit colour upper half blocks in the terminal. It uses the standard library only and has no build step. `checks/js-twin.mjs` is a Node script that compares it with its three.js twin. Do not add third-party packages (numpy included), a `requirements.txt`, a framework, a curses dependency, a backend or analytics unless the project owner explicitly asks.

## Behavior contracts

- Standard library only. `termios` and `tty` are optional: without them (non-POSIX) the clip plays without keyboard or mouse controls.
- The scene logic (the `PAGE` section, down to `END PAGE`) is a line-for-line port of the page's pure code in `ThreeJSSlowSmash/index.html`: `ro`, `ri`, `wallPiece`, `makePieces`, `contact`, `stepBody`, `simulate`, `buildCameraPath`, `placeCamera`, `showFrame`, `setTime`, `scrubbed` and `frame`, plus the three.js r170 vector and quaternion methods they call. Same constants, same function order and names in snake_case, same order of rng calls and the same floating-point operation order, so the same seed gives the same numbers in both. The recording is kept in `array('f')`, as the page keeps it in a `Float32Array`. Keep the two in step, and never change the page to make the port pass.
- Do not use `sum()` on floats inside the port: since Python 3.12 it uses compensated summation and stops matching the page's plain `+=` loops.
- The `PAGE` code calls `js_sin`, `js_cos`, `js_exp`, `js_atan2` and `js_hypot` (the `JS MATH` section), never `math.*`. They are fdlibm ports, and the twin installs the same functions into the page's `Math`. The floor contacts are chaotic: with native maths the twin's recordings end up 1 m apart, so never swap them for `math.sin` and friends.
- Each terminal cell is an upper half block `▀`: foreground = top pixel, background = bottom pixel. The camera has a 32 degree vertical field of view and no roll. The floor, wall and table are traced per pixel and lit by the room and the sun; only the table casts shadows. The glass is ray traced as cones and discs and drawn with transmission, reflection and clearcoat layers, nearest back face then nearest front face. The room is the page's own HDR, decoded in pure Python, and everything is tone mapped with r170's ACES at exposure 1.0.
- The tumbler is 10.5 cm tall with 2.2 mm walls and a 7 mm base. Each drop cuts it into 7 to 9 sectors of jagged wall pieces, a base and 36 chips, plus 260 dust specks. It slides off the table edge at 0.221 s and breaks at 0.604 s; the clip is 3.192 s long. Playback runs at real speed until 0.12 s before the impact, then at the slow-motion rate, holds 1.5 s at the end and starts again. A scrub or a handled key pauses playback for 2.5 s, as the page does.
- The mouse scrubs: any SGR press or motion report sets the clip time to the column's fraction of the width. The wheel is ignored. Unknown key sequences (Home, F-keys, Shift+Up) are skipped, never read as Esc, and a sequence split across reads waits up to 0.25 s for its end.
- Status lines: real time or slow motion, the time from the impact, large pieces and chips, force, bounce, then the clip time, fps, half width and paused.
- Everything that depends only on the terminal size is built once in `View`. The opaque scene is traced again only when the camera moves. The live loop is capped at 30 fps; the break in slow motion (about 45 fps uncapped at 120 × 40) is the slowest, so keep it above 30. Below 12 fps it traces at half width and goes back above 22.
- Two status lines sit at the top: `slow smash · Slow motion 0.10× · 2.396 s · 12 pieces, 36 chips · force 1.00 · bounce 0.30`, then the clip time, frame rate and keys.
- `--at T` makes one drop (seed 1 unless `--seed`), puts the clip at T seconds and prints one plain-text frame (no escape codes, one letter per cell from ` .,:-~=+*vxo%#&W@`) with the two status lines on top, sized to the terminal (`COLUMNS` and `LINES` win), and exits 0. It never touches terminal modes.
- The live view needs at least 40 × 16; below that it shows "Make the terminal at least 40x16." instead of drawing. A resize rebuilds the size tables and keeps the clip running.
- On every exit (`Q`, `Esc`, Ctrl+C or an error) the terminal is restored: input mode, mouse reporting off, cursor shown, alternate screen left. Ctrl+Z only sets a flag; the loop suspends between frames and redraws on return.
- Change the look only when the project owner asks, one part at a time.

## Verification

Byte-compile the script, run the self-checks and the twin check, and print snapshots before committing:

```sh
PYTHONPYCACHEPREFIX="$TMPDIR/pycache" python3 -m py_compile slowsmash.py         # no __pycache__ in the repo
python3 -B slowsmash.py --selftest                                              # exit 0, 11 PASS lines
python3 -B slowsmash.py --selftest-control                                      # exit 1: gravity halved inside simulate()
node checks/js-twin.mjs                                                        # exit 0: --dump-pieces, --dump-sim and --dump-play match the page to 1e-9
node checks/js-twin.mjs --control                                              # exit 1: the page side breaks with 1e-6 more force
COLUMNS=120 LINES=40 python3 -B slowsmash.py --at 3                            # exit 0: 2 status lines, then 38 rows of 120 characters
COLUMNS=30 LINES=10 python3 -B slowsmash.py --at 1                              # exit 0: "Make the terminal at least 40x16."
COLUMNS=120 LINES=40 python3 -B slowsmash.py --bench 90                         # frame rate: slide and fall, break, at rest
```

`checks/js-twin.mjs` cuts the page's code out of `../../ThreeJS/ThreeJSSlowSmash/index.html` (relative to this repository) by name and stops with exit 2 if the page or a function is missing. It loads three.js from the page's `checks/vendor/three.module.js`. If one of those functions changes, port the change here and run the twin check again.

The live view, colours, keys and mouse only show in a real terminal, so ask the owner to run `python3 slowsmash.py` and confirm. Do not use screenshots or recordings unless the project owner explicitly authorizes that exact action in the current request.

## Repository safety

- Use `SUDARSHANCHAUDHARI <sunny.sudarshan@gmail.com>` for Git operations.
- Stage files explicitly; do not use `git add .`.
- Never commit `.env*`, credentials, private keys, host-local state, or generated caches.
- Visibility is not decided yet. Treat everything committed here as if it will be world-readable.
- Do not add GitHub Actions workflows.
