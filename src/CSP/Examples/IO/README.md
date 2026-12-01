# Value-level synchronization

A reader and writer synchronize on input value 1. On input value 2 the reader can proceed alone and the writer remains available. Compare the computed continuations in `sync-on-1` and `interleave-on-2`.

[IO](IO.agda)

From `src/`, check [IO.agda](IO.agda) with

```sh
agda CSP/Examples/IO/IO.agda
```
