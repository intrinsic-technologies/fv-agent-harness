import Harness.Proofs.ImageStep

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (procAddr_val)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)
variable {root ret sp : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}
variable {m m' : Ram} {slot : Fin 16}
open ForkBytes Dispatch
open Sched (M R)
variable {a b p q x y : Word} {i j n u : Nat} {src dst : Fin 16}

theorem imageStep (o : Ordinary r) (h : Reached r k root 0x20bc73)
    (g : ImageRegs r k sp b dst src i) (lt : i < 16384) (bound : sp.toNat ≤ 0x1600000)
    (room : Space (M r k) sp 2) (map : ForkMap r k root dst) (imgs : Images (M r k) dst src) :
    ∃ l, Reached r l root 0x20bc60 ∧ ImageRegs r l sp b dst src i ∧
      Flow r k l (EntryScratch sp dst i) ∧ CopiedEntry (M r k) (M r l) dst src i := by
  have tgt := imgs.target i lt
  have wr := store20bc73 o h map tgt (fun _ hx hit => hit.2 (ptContain dst lt hx))
    (by rw [g.target,g.idx,scaledEight lt,ptLow dst lt]; rfl)
  have ad := ptCellNat src lt; have base := ptNat src
  have rd : Changed r (k+1) root 0x20bc80 6 (imageEntry (M r (k+1)) src i) :=
    load64Step o wr.dest 0x4b (by decide) 6 (.sib 12 (some 15) 3 .none) (by decide) (by decide) (by decide)
      b20bc7c (a := ptCell src i)
      (by change reg (stage r (k+1)) 12 + (reg (stage r (k+1)) 15 <<< 3) + 0 = _
          rw [wr.regs,wr.regs,g.source,g.idx,scaledEight lt]; exact BitVec.add_zero _)
      ⟨by omega,by unfold ceiling; omega,((imgs.source i lt).flow wr.flow).live⟩
  obtain ⟨t,z⟩ := testPage o rd.dest
  have e := imgs.read (sp := sp) (wr.flow.allow (fun _ hx => Or.inr (Or.inl (ptContain dst lt hx)))) bound lt
  rw [rd.val,e] at z
  have br := cond8 o t.dest 4 0xda _ z b20bc84 (by decide)
  have done := br.dest; simp only [decide_eq_true_eq] at done
  have st := rd.still.trans (t.still.trans br.still)
  have reg4 : ImageRegs r (k+4) sp b dst src i := g.move (by
    intro j hj
    have n6 : j ≠ 6 := by rintro rfl; exact (by decide : ¬callee 6) hj
    rw [br.regs,t.regs,rd.other j n6,wr.regs])
  have fl : Flow r k (k+4) (EntryScratch sp dst i) :=
    (wr.flow.allow fun _ hx => Or.inr (Or.inl hx)).trans (.plain st)
  by_cases act : inactivePte (imageEntry (M r k) src i)
  · rw [ite_eq_left act] at done
    refine ⟨_,done,reg4,fl,?_⟩
    unfold CopiedEntry; dsimp only; rw [ite_eq_left act]
    exact ((tgt.flow wr.flow).eq (P := fun _ => False) (.plain st) (fun _ _ => id)).trans wr.val
  rw [ite_eq_right act] at done
  have pre : Flow r k (k+4) (TableScratch sp dst) := fl.allow fun _ => entryMask lt
  have e4 := imgs.read pre bound lt
  obtain ⟨l,d,gl,fl',eq⟩ := activeEntry o done reg4 lt bound (flowSpace fl room)
    (map.flow pre (fun _ => maskTable bound)) (imgs.flow pre bound)
    (by rw [br.regs,t.regs,rd.val,e,e4]) (by rw [e4]; exact act)
  exact ⟨_,d,gl,fl.trans fl',eq.before imgs pre bound lt⟩

theorem imageLoop (o : Ordinary r) (h : Reached r k root 0x20bc73)
    (g : ImageRegs r k sp b dst src 0) (bound : sp.toNat ≤ 0x1600000)
    (room : Space (M r k) sp 2) (map : ForkMap r k root dst) (imgs : Images (M r k) dst src)
    (le : i ≤ 16384) :
    ∃ l, Reached r l root (if i < 16384 then 0x20bc73 else 0x20bca9) ∧ ImageRegs r l sp b dst src i ∧
      Flow r k l (TableScratch sp dst) ∧ ∀ j < i, CopiedEntry (M r k) (M r l) dst src j := by
  induction i with
  | zero => exact ⟨_,h,g,.refl,by intros; omega⟩
  | succ i ih =>
    have lt : i < 16384 := le
    obtain ⟨l,d,gl,fl,prev⟩ := ih (by omega)
    rw [ite_eq_left lt] at d
    obtain ⟨u,step,gu,fl',copied⟩ := imageStep o d gl lt bound (flowSpace fl room)
      (map.flow fl (fun _ => maskTable bound)) (imgs.flow fl bound)
    obtain ⟨done,st,gn⟩ := pageNext o step gu lt
    have last := fl'.trans (.plain st)
    refine ⟨_,done,gn,fl.trans (last.allow fun _ => entryMask lt),?_⟩
    intro j hj
    by_cases eq : j = i
    · subst j
      exact (copied.before imgs fl bound lt).after imgs ((fl.join fl').allow fun _ _ => True.intro)
        (P := fun _ => False) (.plain st) (fun _ _ => id) (fun _ _ => id) lt
    have := ptCellNat dst lt; have := ptCellNat (i := j) dst (by omega); have := ptNat dst
    have := pageNat (i := i) dst (by omega); have := pageNat (i := j) dst (by omega); have := pageBounds dst
    apply (prev j (by omega)).after imgs (fl.allow fun _ _ => True.intro) last _ _ (by omega)
    all_goals intro x hx; unfold EntryScratch RangeMask StackPart at *; omega

end Channel
end JobChannel.HTTPS.Agent.Low
