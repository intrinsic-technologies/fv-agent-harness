import Kernel.Proofs.UserCopyFsStatPlan
import Kernel.Proofs.UserCopyFsStatDenied

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard.Stat
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open RunGuardCold.Fresh (HistKept EndAt)
open SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open SlotModel.FsRun.FamilyFiles (AllowedEntry allowedEntry FdContext fdContext)
open SlotModel.FsRun.FamilyFiles.FstatVisit (EndF)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option pp.structureInstances false

open SlotModel.VisitGetcwd in
theorem cwdOf
    (body : ∀ {w e sig b j i n ip k a l h y x},
      Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i →
      IssuedCall w e sig b j i n ip →
      Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a →
      AtDispatchEntry w e sig b j i ip k a →
      Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h →
      SlotModel.Ready w e h → SlotModel.KernelState h → SlotModel.Kept a h →
      restricted w h.cpu.external → SlotModel.SysTransition.Fresh i (view a) y →
      SlotModel.SysTransition.Handler y 17 0x200cae x → Matches x (view h) →
      ∃ m, Resume.PlanCost e sig (WithSite e sig i (BodyTick w e sig b i)) m l h (fun t c =>
        (EndAt w e sig b l h t c ∧ Result (view c).regs[0]) ∧
        Frame (Window 0x62a9c0 22) h.cpu.external c.cpu.external)) :
    QueueRow (fun r _ _ _ => r = 17) Assembly.Slice.AnswerStop := by
  intro w e sig b j i n ip original call ok queue
  have hb := original.here.boot
  refine complete (P := BodyTick w e sig b i) original call queue (by omega) (fun s => .inl s)
    ?_ (fun _ _ _ edge hit => effects hb edge hit) ?_
  · rintro t u v o (leaf | ⟨⟨_,park⟩,_⟩)
    · exact NetRun.DenialVisit.Leaf.checked hb.1 leaf
    exact ⟨park.strong,park.1.2.2.2.2.1⟩
  intro k a l h x y src pre ent hist rd kc kp hm fresh hd mt
  rw [ok] at hd
  obtain ⟨m,path⟩ := body src call pre ent hist rd kc kp hm fresh hd mt
  exact ⟨m,path.weaken fun out => ⟨⟨out.1.1,out.1.2.nonblocking⟩,out.2⟩⟩

open SlotModel.FsRun.FamilyFiles.FstatVisit in
theorem fstatOf
    (body : ∀ {w e sig b i l h}, FdContext w e i h → SlotModel.KernelHandler w e sig →
      (view h).pc = 0x202c00 → SlotModel.KernelState h → restricted w h.cpu.external →
      ∃ m, 0 < m ∧ Resume.PlanCost e sig (WithSite e sig i (FstatV w e sig i b)) m l h
        (EndF w e sig b l h)) :
    QueueRow (fun r _ _ _ => r = 7) Assembly.Slice.AnswerStop := by
  intro w e sig b j i n ip original call ok queue
  have hb := original.here.boot
  have nr : regRax (traceWith e sig b j).cpu = 7 := BitVec.eq_of_toNat_eq (by simpa using ok)
  by_cases bad : Assembly.Slice.FamilyFiles.FstatBad (traceWith e sig b) j i
  · exact badDescriptor original call nr bad queue
  refine complete (P := BodyTickS w e sig i b) original call queue (by omega)
    (fun s => .inl (NetRun.DenialVisit.RowLeaf.fixed (P := HistKept) s)) ?_ ?_ ?_
  · rintro t u v o (leaf | ⟨_,park⟩)
    · exact NetRun.DenialVisit.RowLeaf.checked hb.1 leaf
    exact ⟨park.strong,park.1.2.2.2.2.1⟩
  · rintro l t cov req span edge (leaf | ⟨⟨out,slot⟩,park⟩)
    · exact (NetRun.DenialVisit.RowLeaf.visitEffects hb edge leaf).update
    refine (outEffects hb edge out park ?_).update
    by_cases zero : i = 0
    · exact zeroAccess hb.1 cov (req zero) (fun s => BodyTickS.base s) span
    exact SlotModel.SysTransition.edgeAccess out.1.1.1.priv.1
      (SlotModel.HighCert.SlotEdgeK.protected hb rfl edge (slot zero) zero)
  intro k a l h x y src pre ent hist rd kc kp hm fresh hd mt
  have pc : (view h).pc = 0x202c00 := by rw [mt.pc,hd.pc,nr]; rfl
  have fd := fdContext src call pre ent hist fresh hd mt rd kp bad
  obtain ⟨count,_,run⟩ := body (b := b) (l := l) fd (SlotModel.kernelHandler call.env) pc kc hm
  exact ⟨count,run.map fun _ _ _ _ _ hit => ⟨liftV hit.1,hit.2⟩⟩

open SlotModel.FsRun.FamilyFiles.VisitStatPath in
theorem statOf
    (body : ∀ {w e sig b j i n ip k a l h y nr x},
      Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i →
      IssuedCall w e sig b j i n ip →
      Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a →
      AtDispatchEntry w e sig b j i ip k a →
      Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h →
      SlotModel.SysTransition.Fresh i (view a) y →
      SlotModel.SysTransition.Handler y nr 0x200cae x → Matches x (view h) →
      AllowedEntry i (view h) → (view h).pc = 0x204250 → SlotModel.Ready w e h →
      SlotModel.KernelState h → restricted w h.cpu.external →
      ∃ m, 0 < m ∧ Resume.PlanCost e sig (WithSite e sig i (VStatTick w e sig i b)) m l h
        (EndF w e sig b l h)) :
    QueueRow (fun r _ _ _ => r = 8 ∨ r = 9) Assembly.Slice.AnswerStop := by
  intro w e sig b j i n ip original call ok queue
  have hb := original.here.boot
  have rax : regRax (traceWith e sig b j).cpu = 8 ∨ regRax (traceWith e sig b j).cpu = 9 := by
    rcases ok with a | a
    · exact .inl (BitVec.eq_of_toNat_eq (by rw [a]; rfl))
    · exact .inr (BitVec.eq_of_toNat_eq (by rw [a]; rfl))
  by_cases cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0
  · exact noCapability original call rax cap queue
  refine complete (P := fun t u v o =>
      NetRun.DenialVisit.Leaf HistKept w e sig t u v o ∨ VStatTick w e sig i b t u v o)
    original call queue (by omega) (fun s => .inl s) ?_ ?_ ?_
  · rintro t u v o (leaf | vt)
    · exact NetRun.DenialVisit.Leaf.checked hb.1 leaf
    exact ⟨(VTick.tick vt).strong,vt.2.1.2.2.2.2.1⟩
  · rintro l t _ _ _ edge (leaf | vt)
    · exact (NetRun.DenialVisit.Leaf.visitEffects hb edge leaf).update
    rcases vt.1 with leaf | resolve | out
    · exact (NetRun.DenialVisit.Leaf.visitEffects hb edge leaf).update
    · exact (SlotModel.FsRun.Resolve.CallTickS.effects hb edge resolve vt.2.1).update
    exact outLift hb edge out vt.2
  intro k a l h x y src pre ent hist rd kc _ hm fresh hd mt
  have pc : (view h).pc = 0x204250 := by
    rw [mt.pc,hd.pc]
    rcases rax with a8 | a9
    · rw [a8]; rfl
    · rw [a9]; rfl
  obtain ⟨m,_,run⟩ := body src call pre ent hist fresh hd mt
    (allowedEntry src ent fresh hd mt cap) pc rd kc hm
  exact ⟨m,run.map fun _ _ _ _ _ hit => ⟨.inr hit.1,hit.2⟩⟩

end Kernel.Proofs.Direct.CopyGuard.Stat
