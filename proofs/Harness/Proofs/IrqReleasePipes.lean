import Harness.Proofs.IrqPipeReplay
import Harness.Proofs.IrqPhysical
import Harness.Proofs.IrqReleaseOpening

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low.Irq
open _root_.JobChannel.Harness
open JobChannel.HTTPS.Agent.Pipes (Tape HoldsBytes actor)
open JobChannel.HTTPS.Agent.Low.Transfer.HybridCopy (physical PipeReadMask)
open JobChannel.HTTPS.Agent.Low.Dispatch (PipeWriteMask)

structure ScheduledPipes (v : View) : Prop where
  write : ∀ {k n : Nat} {log : Tape} {d : Pipe} {root ret buf asked : Word} {data : List UInt8}
    (_prior : CompiledSeries v k log n)
    (_realStart : Open (v.real.state (v.cut k)).cpu.external)
    (_c : Irq.Low.Transfer.HybridCopy.Crossing v (k+n) root (actor d true) buf data.length)
    (_h : Irq.Low.Syscall v (k+n) root ret d true buf asked)
    (_w : Pipes.Window v k n d)
    (_route : Irq.Low.decision v (k+n) d true asked = .copy data.length)
    (_src : HoldsBytes (v.real.state (v.cut (k+n))).cpu.external
      (physical (actor d true) buf.toNat) data)
    (_rows : let t := logSend (afterWrite n (295 + 5 * data.length)) data.length
      SingleTape log n t (t+6) (.send d data)),
    let t := logSend (afterWrite n (295 + 5 * data.length)) data.length
    IrqFlow v.real (v.cut (k+n)) (v.cut (k+(t+6)))
      (PipeWriteMask (irqReg v.real (v.cut (k+n)) 4) d) ∧
    JobChannel.HTTPS.Agent.Pipes.Checked v.real (v.cut k) (expandedTape v k log) (relCut v k (t+6)) ∧
    SingleTape (expandedTape v k log) (relCut v k n) (relHit v k t) (relCut v k (t+6))
      (.send d data) ∧
    JobChannel.HTTPS.Agent.Pipes.sent v.real (v.cut k) (relCut v k (t+6)) d =
      JobChannel.HTTPS.Agent.Pipes.sent v.real (v.cut k) (relCut v k n) d ++ data
  read : ∀ {k n : Nat} {log : Tape} {d : Pipe} {root ret buf asked : Word} {len : Nat}
    (_prior : CompiledSeries v k log n)
    (_realStart : Open (v.real.state (v.cut k)).cpu.external)
    (_c : Irq.Low.Transfer.HybridCopy.Crossing v (k+n) root (actor d false) buf len)
    (_h : Irq.Low.Syscall v (k+n) root ret d false buf asked)
    (_w : Pipes.Window v k n d) (_route : Irq.Low.decision v (k+n) d false asked = .copy len)
    (_rows : let u := afterRead n 77 (295 + 5 * len) len
      SingleTape log n (u+7) (u+19) (.take d
        ((JobChannel.HTTPS.Agent.Pipes.current v.real (v.cut k) (relCut v k n) d).peek len))),
    let u := afterRead n 77 (295 + 5 * len) len
    let bytes := (JobChannel.HTTPS.Agent.Pipes.current v.real (v.cut k) (relCut v k n) d).peek len
    let pa := physical (actor d false) buf.toNat
    IrqFlow v.real (v.cut (k+n)) (v.cut (k+(u+19)))
      (PipeReadMask (irqReg v.real (v.cut (k+n)) 4) d pa len) ∧
    HoldsBytes (v.real.state (v.cut (k+(u+19)))).cpu.external pa bytes ∧
    JobChannel.HTTPS.Agent.Pipes.Checked v.real (v.cut k) (expandedTape v k log) (relCut v k (u+19)) ∧
    SingleTape (expandedTape v k log) (relCut v k n) (relHit v k (u+7))
      (relCut v k (u+19)) (.take d bytes) ∧
    JobChannel.HTTPS.Agent.Pipes.taken v.real (v.cut k) (relCut v k (u+19)) d =
      JobChannel.HTTPS.Agent.Pipes.taken v.real (v.cut k) (relCut v k n) d ++ bytes

end JobChannel.HTTPS.Agent.Low.Irq
