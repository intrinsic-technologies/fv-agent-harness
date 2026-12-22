import Harness.Proofs.NicSysIngress

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
namespace JobChannel.HTTPS.Agent.Low.NicSys
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

open Pipes Loop

open Kernel.Spec.PacketFilter
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow Protected StackPart)
variable {l u : Nat} {sp ret w : Word} {P Q : Word → Prop}

variable {id len buf proc : Word}

variable {slot : Fin 16} {ans : Word} {cfg : FilterConfig}

variable {e : Completion} {f : ByteArray} {status : B}

variable {allowed : Bool}
def accepts (status : B) (allowed : Bool) := complete status && allowed
def clamp (e : Completion) (len : Word) := if len.toNat < e.count.toNat then len else e.count

theorem clampMin (e : Completion) (len : Word) : (clamp e len).toNat = min e.count.toNat len.toNat := by
  unfold clamp
  split <;> omega

theorem clampReg (e : Completion) (len : Word) :
    (((if decide (len.toNat < e.count.toNat) then len.setWidth 32 else e.count.setWidth 32).setWidth 64).setWidth 16).setWidth 64 =
      clamp e len := by
  have bd := countBound e
  unfold clamp
  simp only [decide_eq_true_eq]
  split <;> apply BitVec.eq_of_toNat_eq <;> simp only [BitVec.toNat_setWidth] <;> omega

theorem combine (x y : Bool) :
    ((boolWord x).setWidth 32 &&& (boolWord y).setWidth 32).setWidth 64 = boolWord (x && y) := by
  cases x <;> cases y <;> rfl

theorem rxDecide (o : Ordinary r) (h : Reached r k root 0x2097bd) (z : CheckedRx r k root sp ret proc buf len e status allowed) :
    (accepts status allowed = false ∧ Reached r (k+4) root 0x209817 ∧
      Trace r k (k+4) noneAt ∧ RxRegs r (k+4) root sp ret e ∧ R r (k+4) 0 = again) ∨
    (accepts status allowed = true ∧ Reached r (k+3) root 0x2097c5 ∧ Trace r k (k+3) noneAt ∧
      RxRegs r (k+3) root sp ret e ∧ RxLocal r (k+3) proc buf len sp ∧
      R r (k+3) 12 = rxFrame e ∧ R r (k+3) 3 = e.count) := by
  have stackMin := stackFloor_min
  have b := z.regs.body
  have room := b.room
  have ⟨spLo,spHi⟩ := room
  have off56 : (sp-56).toNat = sp.toNat - 56 := room.off 56 (by decide)
  have off64 : (sp-64).toNat = sp.toNat - 64 := room.off 64 (by decide)
  have off72 : (sp-72).toNat = sp.toNat - 72 := room.off 72 (by decide)
  have s2097bd := op2097bd o h
  obtain ⟨s2097c0,g2097c0⟩ := op2097c0 o s2097bd.dest
  have value : R r (k+1) 15 = boolWord (accepts status allowed) := by
    rw [s2097bd.val,z.flag,z.passed,combine]; rfl
  by_cases ok : accepts status allowed = true
  case neg =>
    have s2097c3 := op2097c3 o s2097c0.dest true (by rw [g2097c0,value,Bool.eq_false_iff.mpr ok]; rfl)
    have s209810 := op209810 o s2097c3.dest
    have walk := (((s2097bd.trace.trans s2097c0.trace).trans s2097c3.trace).trans s209810.trace)
    exact .inl ⟨Bool.eq_false_iff.mpr ok,s209810.dest,walk,
      ⟨b.next o walk emptyOk
      ((s209810.other 4 (by decide)).trans ((s2097c3.regs 4).trans ((s2097c0.regs 4).trans ((s2097bd.other 4 (by decide)).trans (b.ptr)))))
      ((s209810.other 5 (by decide)).trans ((s2097c3.regs 5).trans ((s2097c0.regs 5).trans ((s2097bd.other 5 (by decide)).trans (b.bp))))),
      ((s209810.other 14 (by decide)).trans ((s2097c3.regs 14).trans ((s2097c0.regs 14).trans ((s2097bd.other 14 (by decide)).trans (z.regs.idx))))),
      ((s209810.other 13 (by decide)).trans ((s2097c3.regs 13).trans ((s2097c0.regs 13).trans ((s2097bd.other 13 (by decide)).trans (z.regs.cq)))))⟩,s209810.val⟩
  have s2097c3 := op2097c3 o s2097c0.dest false (by rw [g2097c0,value,ok]; rfl)
  have walk := ((s2097bd.trace.trans s2097c0.trace).trans s2097c3.trace)
  exact .inr ⟨ok,s2097c3.dest,walk,⟨b.next o walk emptyOk
    ((s2097c3.regs 4).trans ((s2097c0.regs 4).trans ((s2097bd.other 4 (by decide)).trans (b.ptr))))
    ((s2097c3.regs 5).trans ((s2097c0.regs 5).trans ((s2097bd.other 5 (by decide)).trans (b.bp)))),
    ((s2097c3.regs 14).trans ((s2097c0.regs 14).trans ((s2097bd.other 14 (by decide)).trans (z.regs.idx)))),
    ((s2097c3.regs 13).trans ((s2097c0.regs 13).trans ((s2097bd.other 13 (by decide)).trans (z.regs.cq))))⟩,
    ⟨(noLoad walk o _ _ (by omega)).trans z.locals.limit,
      (noLoad walk o _ _ (by omega)).trans z.locals.src,
      (noLoad walk o _ _ (by omega)).trans z.locals.dst⟩,
    ((s2097c3.regs 12).trans ((s2097c0.regs 12).trans ((s2097bd.other 12 (by decide)).trans (z.frame)))),((s2097c3.regs 3).trans ((s2097c0.regs 3).trans ((s2097bd.other 3 (by decide)).trans (z.size))))⟩

def RxMove (sp : Word) (ok : Bool) (x : Word) := StackPart sp x ∨ (ok = true ∧ UserByte x)

theorem moveOk {ok : Bool} : Allowed sp (RxMove sp ok) := by
  intro x hx
  rcases hx with h|h
  · exact .inl h
  · exact .inr (.inr (.inr (.inr (.inr h.2))))

theorem rxMove (o : Ordinary r) (env : Runtime r root) (h : Reached r k root 0x2097c5) (cp : CopyDmaCb r root) (z : RxRegs r k root sp ret e)
    (locals : RxLocal r k proc buf len sp) (frame : R r k 12 = rxFrame e) (size : R r k 3 = e.count)
    (ok : Valid e) (deep : stackFloor + 0x100 ≤ sp.toNat) :
    ∃ j, ∃ good : Bool, Reached r j root 0x2097e5 ∧ k+9 ≤ j ∧ Trace r k j (RxMove sp good) ∧
      RxRegs r j root sp ret e ∧ R r j 3 = clamp e len ∧ R r j 0 = (if good then 0 else fault) ∧
      cp.transfer true (k+9) j proc buf (rxFrame e) (clamp e len) good := by
  have stackMax := stackFloor_max
  have stackMin := stackFloor_min
  have b := z.body
  have room := b.room
  have limits := rxBounds ok
  have bd := limits.2.2
  have ⟨spLo,spHi⟩ := room
  have off56 : (sp-56).toNat = sp.toNat - 56 := room.off 56 (by decide)
  have off64 : (sp-64).toNat = sp.toNat - 64 := room.off 64 (by decide)
  have off72 : (sp-72).toNat = sp.toNat - 72 := room.off 72 (by decide)
  have off80 : (sp-80).toNat = sp.toNat - 80 := room.off 80 (by decide)
  have s2097c5 := op2097c5 o h (a := (sp-56)) (by rw [b.bp]; rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl) (env.live h (by unfold DriverPC; decide) _ _ (by unfold Pool; omega)) (locals.limit)
  obtain ⟨s2097c9,g2097c9⟩ := op2097c9 o s2097c5.dest
  have s2097cc := op2097cc o s2097c9.dest
  have s2097cf := op2097cf o s2097cc.dest
  have amount : R r (k+4) 3 = clamp e len := by
    rw [s2097cf.val]
    rw [s2097cc.val,cc,g2097c9,cmpA,s2097c5.val,s2097c5.other 3 (by decide),size,s2097c9.regs 0,s2097c9.regs 3,s2097c5.val,s2097c5.other 3 (by decide),size]; exact clampReg _ _
  have first : Trace r k (k+4) (noneAt) := (((s2097c5.trace.trans s2097c9.trace).trans s2097cc.trace).trans s2097cf.trace)
  have s2097d2 := op2097d2 o s2097cf.dest (a := (sp-64)) (by rw [s2097cf.other 5 (by decide), s2097cc.other 5 (by decide), s2097c9.regs 5, s2097c5.other 5 (by decide), b.bp]; rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl) (env.live s2097cf.dest (by unfold DriverPC; decide) _ _ (by unfold Pool; omega)) ((noLoad first o _ _ (by omega)).trans locals.src)
  have second : Trace r k (k+5) (noneAt) := (first.trans s2097d2.trace)
  have s2097d6 := op2097d6 o s2097d2.dest (a := (sp-72)) (by rw [s2097d2.other 5 (by decide), s2097cf.other 5 (by decide), s2097cc.other 5 (by decide), s2097c9.regs 5, s2097c5.other 5 (by decide), b.bp]; rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl) (env.live s2097d2.dest (by unfold DriverPC; decide) _ _ (by unfold Pool; omega)) ((noLoad second o _ _ (by omega)).trans locals.dst)
  have s2097da := op2097da o s2097d6.dest
  have v2097dd_2 : R r (k+7) 2 = rxFrame e := by
    rw [s2097da.val]
    rw [s2097d6.other 12 (by decide), s2097d2.other 12 (by decide), s2097cf.other 12 (by decide), s2097cc.other 12 (by decide), s2097c9.regs 12, s2097c5.other 12 (by decide), frame]
  have s2097dd := op2097dd o s2097da.dest
  have v2097e0_1 : R r (k+8) 1 = clamp e len := by
    rw [s2097dd.val]
    rw [s2097da.other 3 (by decide), s2097d6.other 3 (by decide), s2097d2.other 3 (by decide), amount]
  have init : Trace r k (k+8) (noneAt) := (((second.trans s2097d6.trace).trans s2097da.trace).trans s2097dd.trace)
  obtain ⟨s2097e0,g2097e0⟩ := op2097e0 o s2097dd.dest (a := (sp-80)) (by rw [s2097dd.other 4 (by decide), s2097da.other 4 (by decide), s2097d6.other 4 (by decide), s2097d2.other 4 (by decide), s2097cf.other 4 (by decide), s2097cc.other 4 (by decide), s2097c9.regs 4, s2097c5.other 4 (by decide), b.ptr]; rw [BitVec.sub_sub]; rfl) (env.cell s2097dd.dest (by unfold DriverPC; decide) (sp-80) (by omega) (by omega))
  have ptr2097e0 : R r (k+9) 4 = (sp-80) := s2097e0.ptr
  have pres2097e0 : ∀ z, z ≠ 4 → R r (k+9) z = R r (k+8) z := s2097e0.regs
  obtain ⟨j,good,back,moved⟩ := cp.run (sp := sp-80) (ret := 0x2097e5) (proc := proc) (buf := buf)
    (frame := rxFrame e) (len := clamp e len) true s2097e0.dest ⟨ptr2097e0,s2097e0.top,cbRoom deep room,by decide⟩
    ((pres2097e0 7 (by decide)).trans ((s2097dd.other 7 (by decide)).trans ((s2097da.other 7 (by decide)).trans ((s2097d6.other 7 (by decide)).trans ((s2097d2.val)))))) ((pres2097e0 6 (by decide)).trans ((s2097dd.other 6 (by decide)).trans ((s2097da.other 6 (by decide)).trans ((s2097d6.val))))) ((pres2097e0 2 (by decide)).trans ((s2097dd.other 2 (by decide)).trans ((v2097dd_2)))) ((pres2097e0 1 (by decide)).trans ((v2097e0_1))) limits.2.1 (by rw [clampMin]; omega)
  have walk : Trace r k j (RxMove sp good) :=
    ((init.beforeStep g2097e0).allow (by intro x hx; left; unfold StackPart; unfold octets at hx; omega)).trans
      (back.trace.allow (by
        intro x hx; rcases hx with h|h
        · left; unfold StackPart at h ⊢; omega
        · exact .inr h))
  exact ⟨j,good,back.dest,back.trace.order,walk,
    ⟨b.callback o walk moveOk back.stack (back.saved.bp.trans ((pres2097e0 5 (by decide)).trans ((s2097dd.other 5 (by decide)).trans ((s2097da.other 5 (by decide)).trans ((s2097d6.other 5 (by decide)).trans ((s2097d2.other 5 (by decide)).trans ((s2097cf.other 5 (by decide)).trans ((s2097cc.other 5 (by decide)).trans ((s2097c9.regs 5).trans ((s2097c5.other 5 (by decide)).trans ((b.bp)))))))))))),
      back.saved.r14.trans ((pres2097e0 14 (by decide)).trans ((s2097dd.other 14 (by decide)).trans ((s2097da.other 14 (by decide)).trans ((s2097d6.other 14 (by decide)).trans ((s2097d2.other 14 (by decide)).trans ((s2097cf.other 14 (by decide)).trans ((s2097cc.other 14 (by decide)).trans ((s2097c9.regs 14).trans ((s2097c5.other 14 (by decide)).trans ((z.idx))))))))))),back.saved.r13.trans ((pres2097e0 13 (by decide)).trans ((s2097dd.other 13 (by decide)).trans ((s2097da.other 13 (by decide)).trans ((s2097d6.other 13 (by decide)).trans ((s2097d2.other 13 (by decide)).trans ((s2097cf.other 13 (by decide)).trans ((s2097cc.other 13 (by decide)).trans ((s2097c9.regs 13).trans ((s2097c5.other 13 (by decide)).trans ((z.cq)))))))))))⟩,
    back.saved.bx.trans ((pres2097e0 3 (by decide)).trans ((s2097dd.other 3 (by decide)).trans ((s2097da.other 3 (by decide)).trans ((s2097d6.other 3 (by decide)).trans ((s2097d2.other 3 (by decide)).trans ((amount))))))),back.val,moved⟩

theorem afterMove (o : Ordinary r) (h : Reached r k root 0x2097e5)
    (z : RxRegs r k root sp ret e) (good : Bool)
    (v : R r k 0 = if good then 0 else fault) (amount : R r k 3 = ans) :
    Reached r (k+4) root 0x209817 ∧ Trace r k (k+4) noneAt ∧
      RxRegs r (k+4) root sp ret e ∧ R r (k+4) 0 = if good then ans else fault := by
  have b := z.body
  obtain ⟨s2097e5,g2097e5⟩ := op2097e5 o h
  obtain ⟨s2097e8,g2097e8⟩ := op2097e8 o s2097e5.dest
  have s2097ef := op2097ef o s2097e8.dest
  have s2097f3 := op2097f3 o s2097ef.dest
  have walk := (((s2097e5.trace.trans s2097e8.trace).trans s2097ef.trace).trans s2097f3.trace)
  refine ⟨s2097f3.dest,walk,⟨b.next o walk emptyOk
    ((s2097f3.regs 4).trans ((s2097ef.other 4 (by decide)).trans ((s2097e8.other 4 (by decide)).trans ((s2097e5.regs 4).trans (b.ptr)))))
    ((s2097f3.regs 5).trans ((s2097ef.other 5 (by decide)).trans ((s2097e8.other 5 (by decide)).trans ((s2097e5.regs 5).trans (b.bp))))),
    ((s2097f3.regs 14).trans ((s2097ef.other 14 (by decide)).trans ((s2097e8.other 14 (by decide)).trans ((s2097e5.regs 14).trans (z.idx))))),
    ((s2097f3.regs 13).trans ((s2097ef.other 13 (by decide)).trans ((s2097e8.other 13 (by decide)).trans ((s2097e5.regs 13).trans (z.cq)))))⟩,?_⟩
  rw [s2097f3.regs,s2097ef.val,g2097e8,g2097e5,s2097e8.other 3 (by decide),
    s2097e5.regs 3,amount,s2097e8.val,v]
  cases good <;> rfl

end JobChannel.HTTPS.Agent.Low.NicSys
