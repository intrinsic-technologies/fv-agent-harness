import Kernel.Proofs.ProcessFileStatSize
import Kernel.Proofs.VisitStatPathLocal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.StatData
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessFiles.StatRecord
open VisitStatPath (VStatTick VStep vFollowLeaf)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b h a c : PlatformState} {k l t : Nat} {i : Fin 16}

def indexOf (a : PlatformState) := (memLoad a.cpu.external 0x123fefc 32).toNat

def Chosen (a : PlatformState) : Prop := (view a).regs[0] = 0 ∧ indexOf a < 256

def Answer (h a f : PlatformState) (i : Fin 16) : Prop :=
  Frame (fun p => Inputs p ∧ ¬ Scratch p) h.cpu.external f.cpu.external ∧
    ((view f).regs[0].toInt < 0 ∨
      (view f).regs[0] = 0 ∧ Chosen a ∧
        (SizeCorrect a.cpu.external (indexOf a) →
          ProcessView.BytesAt f i (view h).regs[2].toNat (Direct.ProcessFiles.StatRecord.record a.cpu.external (indexOf a))))

def Prepared (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (k : Nat) (a h : PlatformState) : Resume.Post := fun t c =>
  StatBuffer w e sig b i k a h t c ∧ Chosen a ∧
    (SizeCorrect a.cpu.external (indexOf a) →
      OnStack c.cpu.external (Direct.ProcessFiles.StatRecord.record a.cpu.external (indexOf a)))

omit [Kernel.Proofs.NetworkConfig] in
theorem lookup (inv : StatResolved (view h).regs (view h).ram (view a))
    (bad : (view a).regs[0] ≠ 0 → (view a).regs[0].msb = true) :
    (∃ cost r, r ≠ KernelObjects.Dispatch.kBlock ∧ r.toInt < 0 ∧
      Framed.Proof cost (view a) (StatReturn (view h).regs (view a).ram r)) ∨
    (Chosen a ∧ Framed.Proof 17 (view a) (Filled (view h).regs (view a).ram (indexOf a))) := by
  by_cases ok : (view a).regs[0] = 0
  · have load := statInode inv ok
    rcases inv.success ok with small | miss
    · refine .inr ⟨⟨ok,small⟩,load.bind (k := 11) ?_⟩
      intro u index
      apply fillRecord (n := (memLoad (view a).ram 0x123fefc 32).toNat) _ small
      rw [BitVec.ofNat_toNat]
      exact index
    · rw [miss] at load
      refine .inl ⟨13,0xfffffffffffffffe,by decide,by decide,load.bind (k := 7) ?_⟩
      intro u index
      exact (statMissing index).bind (k := 5) fun _ ep => ep.finish inv.saved inv.ret
  · have neg := bad ok
    rw [BitVec.msb_eq_toInt,decide_eq_true_eq] at neg
    exact .inl ⟨7,_,inv.nonblocking,neg,statFailed inv ok⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem finishFrame {m : Ram} {y : View} {r : Addr}
    (out : StatReturn (view h).regs m r y) (mt : Matches y (view c))
    (fr : Frame (fun p => Inputs p ∧ ¬ Scratch p) h.cpu.external m) :
    Frame (fun p => Inputs p ∧ ¬ Scratch p) h.cpu.external c.cpu.external := by
  have last : Frame Inputs m c.cpu.external := out.ram ▸ mt.mem
  exact fr.trans (last.mono fun _ hp => hp.1)

theorem stage (start : StatAt w e sig b i l h k a)
    (bad : (view a).regs[0] ≠ 0 → (view a).regs[0].msb = true)
    (handler : KernelHandler w e sig) :
    ∃ n, Resume.PlanCost e sig (VStatTick w e sig i b) n k a (fun t c =>
      (StatEnd w e sig b l h t c ∧ Answer h a c i) ∨ Prepared w e sig b i k a h t c) := by
  rcases lookup start.inv bad with ⟨n,r,nb,neg,done⟩ | ⟨chosen,fill⟩
  · refine ⟨n,(vFollowLeaf (B := VStep w e sig i) (base := b) (k := k) handler
      start.run.ready start.run.kernel (fun hit => .inl hit) done).weaken ?_⟩
    rintro t c ⟨_,last,y,out,mt⟩
    refine .inl ⟨out.endAt mt (start.run.trans last) start.inv.frame nb,
      finishFrame out mt start.inv.frame,.inl ?_⟩
    rw [mt.regs,out.value]
    exact neg
  have first := vFollowLeaf (B := VStep w e sig i) (base := b) (k := k) handler
    start.run.ready start.run.kernel (fun hit => .inl hit) fill
  suffices ∃ m, Resume.PlanCost e sig (VStatTick w e sig i b) (17+m) k a (fun t c =>
      (StatEnd w e sig b l h t c ∧ Answer h a c i) ∨ Prepared w e sig b i k a h t c) by
    obtain ⟨m,path⟩ := this
    exact ⟨17+m,path⟩
  apply RunGuardCold.Cost.bindVariable first
  rintro t c ⟨before,seg1,y,kind,matchY⟩
  obtain ⟨m,call⟩ := (kind.transfer matchY).copy chosen.2
  refine ⟨m,(vFollowLeaf (B := VStep w e sig i) (base := b) (k := t) handler
    seg1.ready seg1.kernel (fun hit => .inl hit) call).weaken ?_⟩
  rintro u d ⟨after,seg2,z,⟨inv,data⟩,matchZ⟩
  have buf := inv.transfer matchZ
  have run := seg1.trans seg2
  have ctx := start.ctx.after run (statFrame buf.2)
  have mem := (before.trans after).fold (fun _ v => restricted w v.cpu.external) start.mem
    fun _ _ _ _ old _ hit => old.frame (hit.run.frame.mono fun _ hp => .inr (.inr hp))
  exact .inr ⟨⟨run,ctx,mem,buf⟩,chosen,fun sz =>
    (data sz).frame (by rw [record_length]; exact Nat.le_refl _) matchZ.mem⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.StatData
