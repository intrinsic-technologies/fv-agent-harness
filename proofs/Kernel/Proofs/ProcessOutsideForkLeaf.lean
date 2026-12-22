import Kernel.Proofs.ProcessOutsideForkPlan
import Kernel.Proofs.ProcessOutsideFollow
import Kernel.Proofs.FamilyForkLocalPrep
import Kernel.Proofs.FamilyForkNoMemFacts

namespace Kernel.Proofs.Registry.PC.ForkJournal
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct Direct.SlotModel.SysTransition Direct.NetRun.DenialVisit
open Direct.LoaderBoundary (AvoidCert Avoids)
open Direct.ProcessOutside.Fork (Bytes)
open Avoid (markOther)
open Mx (unchanged)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def kept (q : Addr) : Prop := Widen Journal.kept q ∨ Bytes q
abbrev Cert := Avoid.OtherCert kept

theorem extend {a : Addr} {n : Nat} {v : BitVec n}
    (old : Avoids (Widen Journal.kept) (Write.store a v).journal)
    (hi : a.toNat + n/8 ≤ 2^64)
    (apart : a.toNat + n/8 ≤ 0x222ae0 ∨ 0x4292e0 ≤ a.toNat) :
    Avoids kept (Write.store a v).journal := by
  have extra : Avoids Bytes (Write.store a v).journal := by
    refine .store old.1 ?_ hi
    intro p hp hit
    have := hit.bounds
    unfold Window at hp
    omega
  exact ⟨old.1,fun p b mem h => h.elim (old.2 p b mem) (extra.2 p b mem)⟩

theorem above {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x1240000) :
    Avoids kept (Write.store a v).journal :=
  extend (PhysicalJournal.above lo hi) (by omega) (by omega)

theorem Checked.SlotModel.SysTransition.result_store
    {x y : View} {i : Fin 16} (h : Testing i x 0x200cd1 y) :
    Cert 2 y (Unwind (memStore x.ram (raxCell i) x.regs[0])) := by
  apply AvoidCert.atPc h.ip
  slot_avoid_step (markOther _ _ ip200cd1 rfl unchanged rfl) with [h.stride,rax_cell,h.value]
  · exact rax_inside i
  · have := rax_nat i
    exact extend (PhysicalJournal.raxKeptLeaf i _) (by omega) (by omega)
  refine AvoidCert.jump (markOther _ _ ip200cd8 rfl unchanged rfl) 0x200ce7 (by decide) (by decide) rfl ?_
  exact .done ⟨rfl,h.sp,h.bx,by simp [h.mem]⟩

leaf_journal_in Kernel.Proofs.Registry.PC.ForkJournal SlotModel.ProcessRun.ForkEntry.search
leaf_journal_in Kernel.Proofs.Registry.PC.ForkJournal SlotModel.ProcessRun.ForkEntry.exhausted
leaf_journal_in Kernel.Proofs.Registry.PC.ForkJournal SlotModel.ProcessRun.ForkAtTarget.choose

end Kernel.Proofs.Registry.PC.ForkJournal

namespace Kernel.Proofs.Direct.ProcessOutside.Fork
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (Widen)
open SlotModel (Selected DataKept kernelHandler KernelChecked)
open SlotModel.ProcessRun.Family (LStep)
open Direct.Schedule.Family (Ctl Rx SaveP)
open Direct.Schedule (SavedReturn)
open FxState (slot)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable [Kernel.Proofs.NetworkConfig]

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k n : Nat} {b : PlatformState} {p : Fin 16} {x : View} {Q : View → Prop}

theorem journalLeaf (sel : Selected w e p b) (he : EnvValid c6iMetalLayout e)
    (cert : Registry.PC.ForkJournal.Cert n x Q) (mt : Direct.Matches x (view b))
    (tables : ∀ y, Q y → Frame BootPT.area x.ram y.ram) :
    Cost e sig (LStep w e sig) n k b (fun l c =>
      Span e sig (LStep w e sig) k b l c ∧ k+n ≤ l ∧
      Selected w e p c ∧ SlotModel.Kept b c ∧ DataKept b c ∧ c.cpu.MXCSR = b.cpu.MXCSR ∧
        ∃ y, Q y ∧ Direct.Matches y (view c)) := by
  have plan := Registry.PC.Avoid.followOther (P := Registry.PC.ForkJournal.kept) (i := k) (sig := sig)
    (fun _ h => h.elim (Widen.input (fun _ hp => Registry.PC.Journal.kept_input hp) _)
      (fun hp => Save.Words.input _ (.inr hp.meta)))
    (kernelHandler he) sel.ready sel.kernel cert mt
  have lifted := plan.map (Q := fun i a d o => LStep w e sig i a d o ∧ test e sig i a)
    (fun _ _ _ _ edge h =>
      ⟨⟨⟨h.1.1.mono (fun _ hp => .inl hp),h.1.2⟩,h.2⟩,
        ofFrame edge (h.1.1.frame.mono fun _ hp => .inr hp)⟩)
  apply (CopyGuard.Caller.PlanCost.history (test := test) (P := LStep w e sig) lifted).weaken
  rintro l c ⟨log,lo,ready,kernel,keep,data,mx,y,out,rel⟩
  have span := log.map (Q := KernelChecked w e sig) fun _ _ _ _ _ step => step.1.1.kernel
  have pt : Frame BootPT.area b.cpu.external c.cpu.external := by
    intro q hq
    have inp := Inputs.tables hq
    exact (rel.mem q inp).trans (((tables y out) q hq).trans (mt.mem q inp).symm)
  exact ⟨log,lo,
    ⟨ready,kernel,sel.system.transfer keep.regs,ready.image sel.image pt,
    keep.root.trans sel.root,KernelChecked.memory span sel.ready ready keep sel.memory,
    by rw [data.debugctl]; exact sel.off⟩,keep,data,mx,y,out,rel⟩

theorem saveRx (env : EnvValid c6iMetalLayout e)
    (sel : Selected w e p b) (mt : Direct.Matches x (view b))
    (ip : x.pc = 0x2074b0) (src : x.regs[7] = slot p)
    (sp : x.regs[4] = 0x123fee8) (word : memLoad x.ram 0x123fee8 64 = 0x20148c) :
    Cost e sig (Ctl (Rx (SaveP w e sig p))) 2 k b
      (fun _ c => Selected w e p c ∧ SlotModel.Kept b c ∧ DataKept b c ∧
        c.cpu.MXCSR = b.cpu.MXCSR ∧ SavedReturn p x 0x20148c b.cpu.MXCSR (view c) ∧
        c.cpu.GPR[4] = 0x123fef0) := by
  apply (Direct.Schedule.Family.forkSaveRx (sig := sig) (k := k) env sel mt ip src sp word).map
  intro t a d o edge s
  refine ⟨s,ofFrame edge (s.1.1.2.2.1.mono ?_)⟩
  intro q h
  refine ⟨Inputs.stable sel.ready.world (Save.Words.input _ (.inr h.meta)),?_⟩
  intro inside
  have := h.bounds
  have := SlotModel.SysTransition.region_nat p inside
  omega

end Kernel.Proofs.Direct.ProcessOutside.Fork
