import Kernel.Proofs.KeyColdJournal
import Kernel.Proofs.NicExecFlagPlan
import Kernel.Proofs.ConsoleRunReportCheck
import Kernel.Proofs.NicAdminProbeSchedule

namespace Kernel.Proofs.Direct.KeyHandoff
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c d : PlatformState} {i j k : Nat} {o : StepObs} {dest : Destination}

theorem Clean.issued {t : BusCpu} {eff : Effect}
    (h : Live.Issued e (raiseSignal (sig i) a) t eff) : Clean e sig i a c o := by
  apply Clean.workspace
  intro _ p v hit
  rw [h.uniform.1.stores,h.raw.bus,(Write.log h.allowed _).1] at hit
  change (p,v) ∈ (eff.write.journal.reverse ++ []).reverse at hit
  simp only [List.append_nil,List.reverse_reverse] at hit
  exact Write.dest h.allowed hit

theorem Clean.dma {t : BusCpu} {eff : Effect}
    (h : FlowCert.DmaIssued e (raiseSignal (sig i) a) t eff) : Clean e sig i a c o := by
  apply Clean.offStack
  intro _ p v hit
  have allowed := h.write
  rw [h.uniform.1.stores,h.raw.bus,(allowed.log _).1] at hit
  change (p,v) ∈ (eff.write.journal.reverse ++ []).reverse at hit
  simp only [List.append_nil,List.reverse_reverse] at hit
  change ¬ (0x1208000 ≤ p.toNat ∧ p.toNat < 0x1209000)
  generalize eff.write = z at allowed hit
  cases z with
  | none => cases hit
  | @store n ptr value =>
    change Inside FlowCert.Dma ptr (n/8) at allowed
    obtain ⟨l,hl,rfl,_⟩ := (BusMemory.entry_iff ptr p value v).mp hit
    have := (allowed.byte l hl).bounds
    omega

variable [Kernel.Proofs.NetworkConfig]

theorem Clean.flow (h : FlowCert.Tracked w e sig i a c o) : Clean e sig i a c o := by
  cases h.evidence with
  | enter trip => exact fun ordinary => (ordinary trip.trip.block).elim
  | leave trip => exact Clean.quiet (.leave trip)
  | ordinary ready back clear path mt =>
    cases path with
    | @issue _ _ _ pc op site ip guard _ =>
      let y := raiseSignal (sig i) a
      have live := ready.raise (sig i)
      have same := mt
      rw [← view_raise (sig i) a] at same
      have rip : y.cpu.RIP = pc := same.pc.trans ip
      rcases site with reg | store
      · obtain ⟨_,issued⟩ := live.issue clear (rip.symm ▸ reg) (reg.stable same guard).1
        exact Clean.issued issued
      · have backed : FlowCert.DmaBacked y.cpu.external := by
          rw [(raised_fields (sig i) a).2.2.2.2.1]
          exact back
        have site' : FlowCert.DmaSite y.cpu.RIP op := rip.symm ▸ store
        let sample := sampleAt (input e y) op.bytes.length y.tsc
        obtain ⟨t,u,wr,raw⟩ := site'.issue live clear backed (store.stable same guard).1 sample
        exact Clean.dma (eff := op.eval (view y) sample) (t := t) ⟨u,wr,raw⟩

theorem Clean.flowGuarded (h : FlowCert.Guarded w e sig i a c o) : Clean e sig i a c o :=
  Clean.flow h.1

theorem Clean.load (h : NicAdmin.LoadCheck w e sig i a c o) : Clean e sig i a c o := by
  rcases h with pause | ⟨_,_,load⟩
  · exact Clean.quiet pause.quiet
  · intro _ _ _ hit
    rw [load.stores] at hit
    cases hit

theorem Clean.read (h : NicAdmin.ReadCheck w e sig i a c o) : Clean e sig i a c o :=
  h.elim Clean.guarded fun r => r.elim Clean.flowGuarded fun s => s.elim Clean.load Clean.bar

theorem Clean.admin (h : NicExec.AdminCheck w e sig i a c o) : Clean e sig i a c o :=
  h.elim Clean.flowGuarded fun r => r.elim Clean.bar Clean.guarded

theorem Clean.clear (h : NicExec.ClearStep w e sig i a c o) : Clean e sig i a c o :=
  Clean.quiet h.1

theorem Clean.stop (h : NicExec.StopStep w e sig i a c o) : Clean e sig i a c o :=
  h.elim Clean.clear Clean.bar

theorem Clean.flag {pc : Addr} {value : BitVec 32}
    (h : NicExec.FlagStep w e sig pc value i a c o) : Clean e sig i a c o := by
  rcases h with pause | write
  · exact Clean.quiet pause.quiet
  · have allowed : (Write.store 0x62a9d8 value).allowed := by
      change Inside Workspace 0x62a9d8 4
      refine ⟨by decide,by decide,?_⟩
      intro p lo hi
      left
      simp only [BitVec.reduceToNat] at lo hi
      omega
    apply Clean.workspace
    intro _ p v hit
    rw [write.journal] at hit
    exact Write.dest allowed hit

theorem Clean.report (h : Console.Report.Check dest w e sig b i a c o) :
    Clean e sig i a c o :=
  Clean.offStack fun ordinary _ _ hit => h.off_stack ordinary hit

end Kernel.Proofs.Direct.KeyHandoff
