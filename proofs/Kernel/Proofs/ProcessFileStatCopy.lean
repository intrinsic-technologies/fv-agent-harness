import Kernel.Proofs.ProcessFileStatDelivery
import Kernel.Proofs.ProcessFileStatLookup

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.StatData
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessFiles.StatRecord
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd)
open Kernel.Proofs.Direct.SlotModel.SysTransition (PhysKeep)
open VisitStatPath (VTick VStatTick VStep OutStepS vFollowLeaf copy32TrackS)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {B : Check} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {base b a h c : PlatformState} {k l t n : Nat} {i : Fin 16} {Q : View → Prop}

theorem copyPlan (handler : KernelHandler w e sig)
    (rd : HighCert.Ready w e a) (kc : KernelState a) (hm : restricted w a.cpu.external)
    (ne : i ≠ 0)
    (sub : ∀ {t u v obs}, OutStepS w e sig i t u v obs → B t u v obs)
    (cert : HighCert.ATrackS w (i ≠ 0) PhysKeep (fun _ => False)
      (UserCopy.Bulk.slotStores true i) n (view a) Q) :
    Resume.PlanCost e sig (VTick B w e sig base) n k a (fun l c =>
      SegEnd w e sig base k a l c ∧ ∃ z, Q z ∧ Direct.HighCert.Matches (fun _ => False) z (view c)) := by
  have root : OutRoot i a := fun zero => (ne zero).elim
  have path := (HighCert.ATrackS.follow (i := k) cert
    (UserCopy.Bulk.slotStores.protects rd.world true i)
    handler rd kc (.refl _) (.refl _) Direct.HighCert.Policy.none trivial
    (fun p => outPause p)).weaken fun h => h.2
  have keep := SysTransition.costCarry
    (H := fun _ z => restricted w z.cpu.external ∧ OutRoot i z)
    (X := VTick B w e sig base) path.history ⟨hm,root⟩ (by
      intro t u v obs _ hit old
      have raw : OutRaw w e sig i t u v obs := ⟨⟨⟨hit.1.1.1,hit.1.1.2.1⟩,hit.1.2⟩,hit.2⟩
      have rich := outPromote raw old.2
      have trace := hit.1.1.1
      refine ⟨⟨sub ⟨rich,ne,HighCert.slotEdgeK_of hit⟩,outPaired base rd.world rich old.1⟩,
        trace.retain old.1,?_⟩
      intro zero v' act
      rw [trace.root] at act
      exact old.2 zero v' act)
  refine (keep.map (Q := VTick B w e sig base) fun _ _ _ _ _ hit => hit.2).history.weaken ?_
  rintro l c ⟨body,_,⟨raw,_,res⟩,_⟩
  refine ⟨(outSeg base (raw.map fun _ _ _ _ _ hit => ⟨⟨⟨hit.1.1.1,hit.1.1.2.1⟩,hit.1.2⟩,hit.2⟩)
    (body.map fun _ _ _ _ _ hit => VTick.tick hit) res).1,?_⟩
  obtain ⟨_,_,_,_,z,post,mt,_⟩ := res
  exact ⟨z,post,mt⟩

theorem afterCopy {u : Nat} {d : PlatformState} {z : View}
    (buf : Prepared w e sig b i k a h t c)
    (start : StatAt w e sig b i l h k a) (handler : KernelHandler w e sig)
    (copy : SegEnd w e sig b t c u d)
    (result : Copy32Result i (view h).regs[2] 0x204302 (view c) z)
    (mt : Direct.HighCert.Matches (fun _ => False) z (view d)) :
    Resume.PlanCost e sig (VStatTick w e sig i b) 5 u d (fun t f =>
      StatEnd w e sig b l h t f ∧ Answer h a f i) := by
  obtain ⟨staged,chosen,data⟩ := buf
  have back := staged.buffer.1.copied staged.buffer.2 result mt.direct.mem mt.pc mt.regs
  have ep := back.finishStat start.inv
  refine (vFollowLeaf (B := VStep w e sig i) (base := b) (k := u) handler
    copy.ready copy.kernel (fun hit => .inl hit) ep).weaken ?_
  rintro v f ⟨steps,last,y,out,rel⟩
  have run := ((start.run.trans staged.run).trans copy).trans last
  have fr := start.inv.frame.trans (copiedFrame back.frame)
  refine ⟨out.endAt rel run fr back.nonblocking,finishFrame out rel fr,?_⟩
  have value : (view f).regs[0] = z.regs[0] := by rw [rel.regs,out.value,mt.regs]
  have epilogue : Frame Inputs (view d).ram (view f).ram := out.ram ▸ rel.mem
  rw [value]
  rcases result.classify with ok | fault
  · exact .inr ⟨ok,chosen,fun sz => delivered staged.ctx.resident.tree result mt epilogue last steps ok
      (record_length _ _) (data sz)⟩
  · exact .inl (by rw [fault]; decide)

theorem finish (start : StatAt w e sig b i l h k a)
    (bad : (view a).regs[0] ≠ 0 → (view a).regs[0].msb = true)
    (entry : AllowedEntry i (view h)) (handler : KernelHandler w e sig) :
    ∃ m, Resume.PlanCost e sig (VStatTick w e sig i b) m k a (fun t c =>
      StatEnd w e sig b l h t c ∧ Answer h a c i) := by
  obtain ⟨n,path⟩ := stage start bad handler
  suffices ∃ m, Resume.PlanCost e sig (VStatTick w e sig i b) (n+m) k a
      (fun t c => StatEnd w e sig b l h t c ∧ Answer h a c i) by
    obtain ⟨m,plan⟩ := this
    exact ⟨n+m,plan⟩
  apply RunGuardCold.Cost.bindVariable path
  intro t c result
  rcases result with done | buf
  · exact ⟨0,.here done⟩
  obtain ⟨len,cert⟩ := copy32TrackS buf.1.buffer.1 entry.proc buf.1.ctx (by decide)
  have copy := copyPlan (B := VStep w e sig i) (base := b) (k := t) handler buf.1.ctx.ready
    buf.1.run.kernel buf.1.mem entry.slot (fun hit => .inr (.inr hit)) cert
  refine ⟨len+1+5,copy.bind ?_⟩
  rintro u d ⟨seg,z,res,mt⟩
  exact afterCopy buf start handler seg res mt

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.StatData
