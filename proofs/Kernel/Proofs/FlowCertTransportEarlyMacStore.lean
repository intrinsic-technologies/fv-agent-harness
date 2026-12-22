import Kernel.Proofs.FlowCertTransportEarlySample
import Kernel.Proofs.NicAdminMacLoop

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open NicExec NicAdmin.Mac.Copy EgressRun
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

variable {v : Fin 6} {P : Check} {R : Resume.Post}

theorem rawHistoryKept (plan : Resume.PlanCost e sig (Kept P) n i b R) :
    Resume.PlanCost e sig (Kept P) n i b
      (fun j c => Span e sig P i b j c ∧ i+n ≤ j ∧ R j c) :=
  plan.history.weaken fun out => ⟨out.1.map (fun _ _ _ _ _ step => step.logged.1),out.2⟩

variable [Kernel.Proofs.NetworkConfig]

theorem macBudget (hw : valid w) (out : Written w e sig v i b j c)
    (before : Frame (Resume.StableByte w) b.cpu.external a.cpu.external) :
    Frame BudgetBytes a.cpu.external c.cpu.external := by
  intro p hp
  have stable := Inputs.stable hw (BudgetBytes.input hp)
  have off : ¬ Window 0x62a9c6 6 p := by
    unfold BudgetBytes Window at hp
    unfold Window
    omega
  exact (out.kept p ⟨stable,off⟩).trans (before p stable).symm

theorem macStoreKept (he : EnvValid c6iMetalLayout e) (pre : Live.Ready w e b)
    (pc : b.cpu.RIP = 0x209a79) (ax : (view b).regs[0] = index v.val)
    (cl : (view b).regs[1].setWidth 8 = (MacLog.byte w v).toBitVec) :
    Resume.PlanCost e sig (Kept (Storing w e sig v i b)) 1 i b (Written w e sig v i b) := by
  have guard := writable ax
  refine Live.single (G := Resume.Eligible sig)
    (I := fun k a => Live.Ready w e a ∧ Span e sig (PC.protect (Guarded w e sig)) i b k a ∧
      Matches (view b) (view a) ∧ Frame (Resume.StableByte w) b.cpu.external a.cpu.external)
    ⟨pre,.zero _ _,.refl _,.refl _⟩ ?_ ?_
  · rintro k a _ _ ⟨ha,path,mt,fr⟩ blocked
    have raised := ha.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.cpu.free,raised.cpu.run.movss⟩
    have here : a.cpu.RIP = 0x209a79 := mt.pc.trans pc
    obtain ⟨c,o,wit,post,carry⟩ := Live.measure ha ip209a79 here (ip209a79.stable mt guard).1 clear
    have res := wit.resultFrom ip209a79 mt guard
    have skip : PC.skip a := by unfold PC.skip; rw [here]; decide
    have other : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by rw [here]; decide
    suffices done : Written w e sig v i b (k+1) c from
      ⟨c,o,wit.edge,⟨⟨⟨⟨.issue ip209a79 wit,skip⟩,.inr done⟩,skip⟩,
        other,macBudget ha.cpu.world done fr⟩,
        done,carry⟩
    refine ⟨post,?_,res.regs,res.flags,?_,k,a,o,rfl,path,wit,?_,?_⟩
    · exact res.pc.trans (show b.cpu.RIP + 6 = 0x209a7f by rw [pc]; rfl)
    · have stable := stableResult ip209a79 wit mt guard fr
      change Frame _ (memStore b.cpu.external ((view b).ea (.base 0 (.d32 0x62a9cc)) 6)
        ((view b).regs[1].setWidth 8)) c.cpu.external at stable
      rw [toSlot ax,cl] at stable
      exact stable
    · change (view a).regs[0] = _
      rw [mt.regs,ax]
    · change (view a).regs[1].setWidth 8 = _
      rw [mt.regs,cl]
  · rintro k a _ _ ⟨ha,path,mt,fr⟩ go
    have here : a.cpu.RIP = 0x209a79 := mt.pc.trans pc
    obtain ⟨d,c,o,r,trip⟩ := Nmi.liveRoundTripWitness ha.cpu.world he ha.cpu ha.context
      (here.symm ▸ ip209a79.bytes.1) ha.precise ha.dma ha.bar go
    have protectedSteps := Kept.detour (P := Guarded w e sig) ha trip
      (by rw [here]; unfold OutsideEntry; decide)
      ⟨.enter ha trip,.enter trip.trip.delivery⟩ ⟨.leave trip,.leave trip.trip.restore⟩
    exact ⟨_,c,protectedSteps.map (fun _ _ _ _ _ q =>
      q.relabel ⟨⟨q.logged.1.1,q.logged.2⟩,.inl q.logged.1.2⟩),⟨ha.resume trip,
      path.trans (protectedSteps.span.map fun _ _ _ _ _ q => q.logged),
      mt.trans (Live.resumeMatches trip),fr.trans trip.trip.restore.frame⟩,
      trip.consumes⟩

end Kernel.Proofs.Direct.NetRun.Early
