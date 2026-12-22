import Kernel.Proofs.FlowCertTransportEarlyPageChecks
import Kernel.Proofs.FlowCertTransportEarlyTimed
import Kernel.Proofs.FlowCertTransportEarlyPageByte
import Kernel.Proofs.ConsoleRunToStage

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early.Install
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Elf EntryRestore EntryRestore.Rep
open Kernel.Proofs.Registry Console Console.Payload
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {z b a c t f : PlatformState} {i j k l r s n count : Nat} {up : Bool}
  {R : Resume.Post}

theorem copyRead (path : Resume.PlanCost e sig (Kept (NicExec.Guarded w e sig)) n i b R) :
    Resume.PlanCost e sig (Kept (CopyCheck w e sig)) n i b R :=
  path.map fun _ _ _ _ _ h => h.relabel (.inl h.logged.1)

theorem copyStore (path : Resume.PlanCost e sig (Kept (PageStore.Checked w e sig)) n i b R) :
    Resume.PlanCost e sig (Kept (CopyCheck w e sig)) n i b R :=
  path.map fun _ _ _ _ _ h => h.relabel (.inr h.logged.1)

theorem enterMac (he : EnvValid c6iMetalLayout e)
    (fields : Report.Fields w.deviceMac up count b.cpu.external)
    (h : Handoff.Entered w e sig s z i b) (dma : FlowCert.DmaBacked b.cpu.external) :
    Resume.PlanCost e sig (Kept (CopyCheck w e sig)) 6 i b
      (MacCopy w e sig i b up 0) := by
  have ready : HighCert.Ready w e b := ⟨h.ready,h.mapped.root,h.mapped.pt,dma⟩
  have op := PageStore.version (x := view b) h.mapped.page h.pc h.di
  apply (copyStore (Page.putByte (sig := sig) (i := i) op (by decide) he ready)).bind (m := 5)
  intro k c put
  have update : Changed w 0 1 b c :=
    changed (b := b) (f := c) (.refl _) put (.refl _) (by decide) rfl
  have current := fields.frame (update.frame.mono (fieldsOutside h.ready.cpu.world))
  have cert := Early.Checked.Console.Payload.macEntry (x := view c) put.pc current
  have step := Install.timed (sig := sig) (i := k) he put.ready.toReady cert
  exact (copyRead step).weaken fun post => MacCopy.start h put post

theorem macOne (he : EnvValid c6iMetalLayout e)
    (fields : Report.Fields w.deviceMac up count b.cpu.external)
    (h : MacCopy w e sig i b up n j a) (lt : n < 6) :
    Resume.PlanCost e sig (Kept (CopyCheck w e sig)) 6 j a
      (MacCopy w e sig i b up (n+1)) := by
  have ip := h.pc.trans (ite_eq_right (Nat.ne_of_lt lt))
  have current := fields.frame (h.frame.mono (fieldsOutside h.ready.cpu.world))
  have load := Early.Checked.Console.Payload.selectMac (x := view a) ip h.si h.cx lt h.mask current
  have rd := Install.timed (sig := sig) (i := j) he h.ready.toReady load
  apply (copyRead rd).bind (m := 4)
  intro k c first
  have read := h.loaded first
  have cx := (read.keep 1 (by decide) (by decide)).trans h.cx
  have di := (read.keep 7 (by decide) (by decide)).trans h.di
  have op := PageStore.mac (x := view c) read.mapped.page lt read.pc di cx
  apply (copyStore (Page.putByte (i := k) (sig := sig) op (by decide) he read.ready)).bind (m := 3)
  intro l t put
  have index : t.cpu.GPR[1] = bump n := by rw [put.regs,cx]
  have cert := Early.Checked.Console.Masked.advance_mac (x := view t) put.pc index lt
  have last := Install.timed (sig := sig) (i := l) he put.ready.toReady cert
  exact (copyRead last).weaken fun post => h.advance lt read put post

theorem macPlan (he : EnvValid c6iMetalLayout e) (head : Handoff.Entered w e sig s z i b)
    (dma : FlowCert.DmaBacked b.cpu.external)
    (fields : Report.Fields w.deviceMac up count b.cpu.external) (hi : n ≤ 6) :
    Resume.PlanCost e sig (Kept (CopyCheck w e sig)) (macCost+6*n) i b
      (MacCopy w e sig i b up n) := by
  induction n with
  | zero => exact enterMac he fields head dma
  | succ n ih =>
    rw [Nat.mul_succ 6 n,← Nat.add_assoc macCost (6*n) 6]
    exact (ih (by omega)).bind fun h => macOne he fields h (by omega)

theorem stageEntry (he : EnvValid c6iMetalLayout e) (head : Handoff.Entered w e sig s z i b)
    (dma : FlowCert.DmaBacked b.cpu.external)
    (fields : Report.Fields w.deviceMac up count b.cpu.external) :
    Resume.PlanCost e sig (Kept (CopyCheck w e sig)) stageCost i b
      (BeforeStage w e sig i b up) := by
  have path := macPlan he head dma fields (Nat.le_refl 6)
  apply path.bind (m := 3)
  intro j a h
  have ip := h.pc.trans (ite_eq_left rfl)
  have cert := Early.Checked.Borrow.stage_start (x := view a) ip
  have step := Install.timed (sig := sig) (i := j) he h.ready.toReady cert
  exact (copyRead step).weaken fun post => beforeStage h post

end Kernel.Proofs.Direct.NetRun.Early.Install
