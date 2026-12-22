import Harness.Proofs.ImageLayout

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

structure ImageRegs (r : KernelRun) (k : Nat) (sp bp : Word) (dst src : Fin 16) (i : Nat) : Prop where
  idx : reg (stage r k) 15 = num i
  ptr : reg (stage r k) 4 = sp
  frame : reg (stage r k) 5 = bp
  source : reg (stage r k) 12 = ptBlock src
  target : reg (stage r k) 13 = ptBlock dst
  limit : reg (stage r k) 14 = num (Hybrid.hugePages src)
  page : reg (stage r k) 3 = slotPage dst i

theorem ImageRegs.move (g : ImageRegs r k sp b dst src i)
    (eq : ∀ j, callee j → reg (stage r l) j = reg (stage r k) j) :
    ImageRegs r l sp b dst src i :=
  ⟨(eq 15 (by decide)).trans g.idx,(eq 4 (by decide)).trans g.ptr,(eq 5 (by decide)).trans g.frame,
   (eq 12 (by decide)).trans g.source,(eq 13 (by decide)).trans g.target,
   (eq 14 (by decide)).trans g.limit,(eq 3 (by decide)).trans g.page⟩

theorem pageNext (o : Ordinary r) (h : Reached r k root 0x20bc60)
    (g : ImageRegs r k sp b dst src i) (lt : i < 16384) :
    Reached r (k+4) root (if i+1 < 16384 then 0x20bc73 else 0x20bca9) ∧
    Still r k (k+4) ∧ ImageRegs r (k+4) sp b dst src (i+1) := by
  have t : Changed r k root 0x20bc63 15 (reg (stage r k) 15 + 1) :=
    inc64Step o h 0x49 0xc7 (by decide) rfl rfl b20bc60
  have u := bumpPage o t.dest
  have next : reg (stage r (k+2)) 15 = num (i+1) := by
    rw [u.other 15 (by decide),t.val,g.idx,num_inc]
  obtain ⟨v,f⟩ := cmp64Imm32Step o u.dest 0x49 0xff 16384 (by decide) rfl rfl b20bc6a
  have z : cc (stage r (k+3)) 4 = decide (¬i+1 < 16384) := by
    rw [cc,f,condHolds_4,cmpSpec_ZF]
    change (reg (stage r (k+2)) 15 == 16384#64) = _
    rw [next,Bool.eq_iff_iff,beq_iff_eq,← BitVec.toNat_inj,num_small (by omega),decide_eq_true_eq]
    change i+1 = 16384 ↔ _; omega
  have br := cond8 o v.dest 4 0x36 _ z b20bc71 (by decide)
  have done := br.dest; simp only [decide_eq_true_eq,ite_not] at done
  refine ⟨done,t.still.trans (u.still.trans (v.still.trans br.still)),
    by rw [br.regs,v.regs,next],?_,?_,?_,?_,?_,?_⟩
  all_goals rw [br.regs,v.regs]
  · rw [u.other 4 (by decide),t.other 4 (by decide),g.ptr]
  · rw [u.other 5 (by decide),t.other 5 (by decide),g.frame]
  · rw [u.other 12 (by decide),t.other 12 (by decide),g.source]
  · rw [u.other 13 (by decide),t.other 13 (by decide),g.target]
  · rw [u.other 14 (by decide),t.other 14 (by decide),g.limit]
  · rw [u.val,t.other 3 (by decide),g.page,slotPage,slotPage,BitVec.add_assoc]
    change _ + (num (4096*i) + num 4096) = _
    rw [show num (4096*i) + num 4096 = num (4096*i+4096) from (BitVec.ofNat_add ..).symm,
      Nat.mul_succ]

theorem activeEntry (o : Ordinary r) (h : Reached r k root 0x20bc86)
    (g : ImageRegs r k sp b dst src i) (lt : i < 16384) (bound : sp.toNat ≤ 0x1600000)
    (room : Space (M r k) sp 2) (map : ForkMap r k root dst) (imgs : Images (M r k) dst src)
    (si : reg (stage r k) 6 = imageEntry (M r k) src i) (act : ¬ inactivePte (imageEntry (M r k) src i)) :
    ∃ l, Reached r l root 0x20bc60 ∧ ImageRegs r l sp b dst src i ∧
      Flow r k l (EntryScratch sp dst i) ∧ CopiedEntry (M r k) (M r l) dst src i := by
  obtain ⟨out,inp,off⟩ := imgs.pages i lt act
  have sep : ApartPages (slotPage dst i) (fromPte (imageEntry (M r k) src i)) := by
    apply Classical.byContradiction; intro hn
    unfold ApartPages at hn
    rcases Nat.le_total (slotPage dst i).toNat (fromPte (imageEntry (M r k) src i)).toNat with le | le
    · exact off _ ⟨Nat.le_refl _,by omega⟩ (pageContain dst lt ⟨le,by omega⟩)
    · exact off _ ⟨le,by omega⟩ (pageContain dst lt ⟨Nat.le_refl _,by omega⟩)
  have a0 := op20bc86 o h
  have a1 := op20bc90 o a0.dest
  have a2 : Changed r (k+2) root 0x20bc96 7 (reg (stage r (k+2)) 3) :=
    mov64RRStep o a1.dest 0x48 0xdf (by decide) rfl b20bc93
  have st := a0.still.trans (a1.still.trans a2.still)
  have t := call o a2.dest (by rw [a2.other 4 (by decide),a1.other 4 (by decide),a0.other 4 (by decide),g.ptr])
    (((Flow.plain (P := fun _ => False) st).cell room.fst)) 0xffffb2f5 b20bc96 (by decide)
  have bd := sub8Bound room.fst
  have start := (Flow.plain st).trans (Flow.push t bd)
  obtain ⟨l,res,copied⟩ := kcopy_page o t.dest t.ptr ⟨t.keep (((Flow.plain (P := fun _ => False) st).cell room.fst)),t.top⟩
    (start.cell room.rest.fst) (by decide)
    (map.flow start (by intro x hx hit; have : 0x1a00000 ≤ x.toNat := hx.1.1; have := hit.2; omega))
    (out.flow start) (inp.flow start) sep (by rw [t.regs 7 (by decide),a2.val,a1.other 3 (by decide),a0.other 3 (by decide),g.page])
    (by rw [t.regs 6 (by decide),a2.other 6 (by decide),a1.val,a0.other 6 (by decide),a0.val,si]; rfl)
  have mid : Flow r k l (EntryScratch sp dst i) :=
    (start.allow fun _ => Or.inl).trans (res.flow.allow (by
      rintro x (hs|hp)
      · exact Or.inl ⟨hs.1,by have := hs.2; omega⟩
      · exact .inr (.inr hp)))
  have gl : ImageRegs r l sp b dst src i := g.move (by
    intro j hj
    by_cases eq : j = 4
    · subst j; exact res.rsp.trans ((BitVec.sub_add_cancel sp 8).trans g.ptr.symm)
    have n6 : j ≠ 6 := by rintro rfl; exact (by decide : ¬callee 6) hj
    have n7 : j ≠ 7 := by rintro rfl; exact (by decide : ¬callee 7) hj
    have n0 : j ≠ 0 := by rintro rfl; exact (by decide : ¬callee 0) hj
    rw [res.callee j hj eq,t.regs j eq,a2.other j n7,a1.other j n6,a0.other j n0])
  have a3 : Changed r l root 0x20bc9e 0 (reg (stage r l) 3) :=
    mov64RRStep o res.dest 0x48 0xd8 (by decide) rfl b20bc9b
  have a4 : Changed r (l+1) root 0x20bca2 0 (reg (stage r (l+1)) 0 ||| 0x67) :=
    Trap.or64Imm8Step o a3.dest 0x48 0xc8 0x67 (by decide) rfl rfl b20bc9e
  have pre := mid.trans (.plain (a3.still.trans a4.still))
  have tgt := imgs.target i lt
  have wr := store20bca2 o a4.dest
    (map.flow (pre.allow fun _ => entryMask lt) (fun _ => maskTable bound)) (tgt.flow pre)
    (fun _ hx hit => hit.2 (ptContain dst lt hx))
    (by rw [a4.other 13 (by decide),a3.other 13 (by decide),gl.target,
      a4.other 15 (by decide),a3.other 15 (by decide),gl.idx,scaledEight lt,ptLow dst lt]; rfl)
  have jmp := jump8 o wr.dest 0xb7 b20bca7 (by decide)
  have tail := wr.flow.trans (.plain jmp.still)
  refine ⟨l+4,jmp.dest,gl.move ?_,pre.trans (tail.allow fun _ hx => .inr (.inl hx)),?_⟩
  · intro j hj
    have n0 : j ≠ 0 := by rintro rfl; exact (by decide : ¬callee 0) hj
    rw [jmp.regs,wr.regs,a4.other j n0,a3.other j n0]
  unfold CopiedEntry; dsimp only; rw [ite_eq_right act]
  refine ⟨?_,?_⟩
  · have e := ((tgt.flow (pre.join wr.flow)).eq (P := fun _ => False) (.plain jmp.still)
      (fun _ _ => id)).trans wr.val
    rw [a4.val,a3.val,gl.page] at e; exact e
  intro j hj
  refine ((out.flow mid).keep ((Flow.plain (a3.still.trans a4.still)).trans tail) ?_ hj).trans
    ((copied j hj).trans (inp.keep start ?_ hj))
  · intro x hx; have := ptCellNat dst lt; have := ptNat dst; have := out.lo; unfold RangeMask at *; omega
  · intro x hx hs; have := inp.lo; have := hs.2; unfold RangeMask at *; omega

end Channel
end JobChannel.HTTPS.Agent.Low
