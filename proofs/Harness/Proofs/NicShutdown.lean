import Harness.Proofs.NicDoneOps

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace JobChannel.HTTPS.Agent.Low.NicDone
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
open NicSys
variable {id len : Word}

def Command (r : KernelRun) (k : Nat) (sp : Word) (sq : Bool) :=
  D r k (sp-72) 16 = 0 ∧ D r k (sp-70) 8 = (if sq then 2 else 4) ∧
  if sq then
    D r k (sp-69) 8 = 0 ∧ D r k (sp-68) 32 = 0x200000 ∧
    D r k (sp-16) 64 = 0 ∧ D r k (sp-24) 64 = 0 ∧ D r k (sp-32) 64 = 0 ∧
    D r k (sp-40) 64 = 0 ∧ D r k (sp-48) 64 = 0 ∧ D r k (sp-56) 64 = 0 ∧ D r k (sp-64) 64 = 0
  else
    D r k (sp-69) 64 = 0 ∧ D r k (sp-61) 64 = 0 ∧ D r k (sp-53) 64 = 0 ∧
    D r k (sp-45) 64 = 0 ∧ D r k (sp-37) 64 = 0 ∧ D r k (sp-29) 64 = 0 ∧
    D r k (sp-21) 64 = 0 ∧ D r k (sp-13) 40 = 0

def resume (sq : Bool) : Word := if sq then 0x20a0bd else 0x20a122

structure AdminCall (r : KernelRun) (k : Nat) (root sp : Word) (sq : Bool) : Prop where
  dest : Reached r k root 0x209d70
  ptr : R r k 4 = sp-144
  top : D r k (sp-144) 64 = resume sq
  bp : R r k 5 = sp-8
  cmd : R r k 7 = sp-72
  reply : R r k 6 = sp-136
  timeout : R r k 2 = 10000000
  polls : R r k 1 = 1000000
  lo : stackFloor + 0x100 ≤ sp.toNat
  hi : sp.toNat+8 ≤ 0x1600000
  image : Command r k sp sq

def AdminIO (x : Word) := fields 0x62a9e0 2 x ∨ fields 0x1601000 2048 x ∨ fields 0xa800002c 4 x
def DestroyMask (sp x : Word) := StackPart sp x ∨ AdminIO x

def AdminMask (sp x : Word) :=
  StackPart (sp-144) x ∨ fields (sp-136) 64 x ∨ fields (sp-72) 2 x ∨
    fields (sp-69) 1 x ∨ AdminIO x

structure AdminSubmitCb (r : KernelRun) (root : Word) : Prop where
  run : ∀ {k sp sq}, AdminCall r k root sp sq →
    ∃ l ok, AbiReturn r k l root (sp-144) (resume sq) (boolWord ok) (AdminMask sp)

theorem prepareSQ (o : Ordinary r) (env : Env r root) (h : Reached r k root 0x20a05b)
    (ptr : R r k 4 = sp-136) (bp : R r k 5 = sp-8)
    (lo : stackFloor + 0x100 ≤ sp.toNat) (hi : sp.toNat+8 ≤ 0x1600000) :
    AdminCall r (k+15) root sp true ∧ Trace r k (k+15) (StackPart (sp-8)) := by
  have stackMax := stackFloor_max
  have stackMin := stackFloor_min
  have off8 : (sp-8).toNat = sp.toNat-8 := subNat sp 8 (by omega)
  have off16 : (sp-16).toNat = sp.toNat-16 := subNat sp 16 (by omega)
  have off24 : (sp-24).toNat = sp.toNat-24 := subNat sp 24 (by omega)
  have off32 : (sp-32).toNat = sp.toNat-32 := subNat sp 32 (by omega)
  have off40 : (sp-40).toNat = sp.toNat-40 := subNat sp 40 (by omega)
  have off48 : (sp-48).toNat = sp.toNat-48 := subNat sp 48 (by omega)
  have off56 : (sp-56).toNat = sp.toNat-56 := subNat sp 56 (by omega)
  have off64 : (sp-64).toNat = sp.toNat-64 := subNat sp 64 (by omega)
  have off68 : (sp-68).toNat = sp.toNat-68 := subNat sp 68 (by omega)
  have off69 : (sp-69).toNat = sp.toNat-69 := subNat sp 69 (by omega)
  have off70 : (sp-70).toNat = sp.toNat-70 := subNat sp 70 (by omega)
  have off72 : (sp-72).toNat = sp.toNat-72 := subNat sp 72 (by omega)
  have off144 : (sp-144).toNat = sp.toNat-144 := subNat sp 144 (by omega)
  have w0 := op20a05b o h (a := sp-72)
    (by rw [bp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.wr h (by unfold DonePC; decide) _ _ (.inl ⟨by omega,by omega⟩))
  have b1 : R r (k+1) 5 = sp-8 := (w0.regs 5).trans bp
  have w1 := op20a063 o w0.dest (a := sp-16)
    (by rw [b1,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.wr w0.dest (by unfold DonePC; decide) _ _ (.inl ⟨by omega,by omega⟩))
  have b2 : R r (k+2) 5 = sp-8 := (w1.regs 5).trans b1
  have w2 := op20a06b o w1.dest (a := sp-24)
    (by rw [b2,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.wr w1.dest (by unfold DonePC; decide) _ _ (.inl ⟨by omega,by omega⟩))
  have b3 : R r (k+3) 5 = sp-8 := (w2.regs 5).trans b2
  have w3 := op20a073 o w2.dest (a := sp-32)
    (by rw [b3,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.wr w2.dest (by unfold DonePC; decide) _ _ (.inl ⟨by omega,by omega⟩))
  have b4 : R r (k+4) 5 = sp-8 := (w3.regs 5).trans b3
  have w4 := op20a07b o w3.dest (a := sp-40)
    (by rw [b4,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.wr w3.dest (by unfold DonePC; decide) _ _ (.inl ⟨by omega,by omega⟩))
  have b5 : R r (k+5) 5 = sp-8 := (w4.regs 5).trans b4
  have w5 := op20a083 o w4.dest (a := sp-48)
    (by rw [b5,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.wr w4.dest (by unfold DonePC; decide) _ _ (.inl ⟨by omega,by omega⟩))
  have b6 : R r (k+6) 5 = sp-8 := (w5.regs 5).trans b5
  have w6 := op20a08b o w5.dest (a := sp-56)
    (by rw [b6,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.wr w5.dest (by unfold DonePC; decide) _ _ (.inl ⟨by omega,by omega⟩))
  have b7 : R r (k+7) 5 = sp-8 := (w6.regs 5).trans b6
  have w7 := op20a093 o w6.dest (a := sp-64)
    (by rw [b7,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.wr w6.dest (by unfold DonePC; decide) _ _ (.inl ⟨by omega,by omega⟩))
  have b8 : R r (k+8) 5 = sp-8 := (w7.regs 5).trans b7
  have w8 := op20a09b o w7.dest (a := sp-70)
    (by rw [b8,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.wr w7.dest (by unfold DonePC; decide) _ _ (.inl ⟨by omega,by omega⟩))
  have b9 : R r (k+9) 5 = sp-8 := (w8.regs 5).trans b8
  have w9 := op20a09f o w8.dest (a := sp-68)
    (by rw [b9,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.wr w8.dest (by unfold DonePC; decide) _ _ (.inl ⟨by omega,by omega⟩))
  have b10 : R r (k+10) 5 = sp-8 := (w9.regs 5).trans b9
  have a := op20a0a6 o w9.dest
  have b := op20a0aa o a.dest
  have d := op20a0ae o b.dest
  have f := op20a0b3 o d.dest
  have ps : R r (k+14) 4 - 8 = sp-144 := by
    rw [f.other 4 (by decide),d.other 4 (by decide),b.other 4 (by decide),a.other 4 (by decide),w9.regs 4,w8.regs 4,w7.regs 4,w6.regs 4,w5.regs 4,w4.regs 4,w3.regs 4,w2.regs 4,w1.regs 4,w0.regs 4,ptr,BitVec.sub_sub]
    rfl
  obtain ⟨c,tc⟩ := op20a0b8 o f.dest ps
    (env.cell f.dest (by unfold DonePC; decide) _ (by omega) (by omega))
  have endTr := (((a.trace.trans b.trace).trans d.trace).trans f.trace).beforeStep tc
  have tail9 := w9.trace.join endTr
  have tail8 := w8.trace.join tail9
  have tail7 := w7.trace.join tail8
  have tail6 := w6.trace.join tail7
  have tail5 := w5.trace.join tail6
  have tail4 := w4.trace.join tail5
  have tail3 := w3.trace.join tail4
  have tail2 := w2.trace.join tail3
  have tail1 := w1.trace.join tail2
  have tail0 := w0.trace.join tail1
  have tr : Trace r k (k+15) (StackPart (sp-8)) := by
    apply tail0.allow
    intro x hx
    unfold StackPart
    simp only [octets,fields] at hx
    omega
  refine ⟨⟨c.dest,pushPtr c,c.top,?_,?_,?_,?_,?_,lo,hi,?_⟩,tr⟩
  · rw [pushRegs c 5 (by decide),f.other 5 (by decide),d.other 5 (by decide),b.other 5 (by decide),a.other 5 (by decide),b10]
  · rw [pushRegs c 7 (by decide),f.other 7 (by decide),d.other 7 (by decide),b.other 7 (by decide),a.val,b10,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]
    rfl
  · rw [pushRegs c 6 (by decide),f.other 6 (by decide),d.other 6 (by decide),b.val,a.other 5 (by decide),b10,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]
    rfl
  · exact (pushRegs c 2 (by decide)).trans ((f.other 2 (by decide)).trans d.val)
  · exact (pushRegs c 1 (by decide)).trans f.val
  · unfold Command
    simp only [↓reduceIte]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · refine (tail1.load o _ _ (by omega) (by
        intro x hx hq
        simp only [fields,octets] at hx hq
        omega)).trans ?_
      have z : D r (k+1) (sp-72) 64 = 0 := w0.load (by omega) (by decide) (by decide)
      have e := X86Proofs.Refine.extractLsb'_memLoad (M r (k+1)) (sp-72) (n := 64)
        0 16 (by decide) (by decide) (by decide)
      rw [show sp-72 + BitVec.ofNat 64 (0/8) = sp-72 by
        simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl] at e
      unfold D at z ⊢
      rw [←e,z]
      rfl
    · refine (tail9.load o _ _ (by omega) (by
        intro x hx hq
        simp only [fields,octets] at hx hq
        omega)).trans ?_
      exact w8.load (by omega) (by decide) (by decide)
    · refine (tail1.load o _ _ (by omega) (by
        intro x hx hq
        simp only [fields,octets] at hx hq
        omega)).trans ?_
      have z : D r (k+1) (sp-72) 64 = 0 := w0.load (by omega) (by decide) (by decide)
      have e := X86Proofs.Refine.extractLsb'_memLoad (M r (k+1)) (sp-72) (n := 64)
        24 8 (by decide) (by decide) (by decide)
      rw [show sp-72 + BitVec.ofNat 64 (24/8) = sp-69 by
        simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl] at e
      unfold D at z ⊢
      rw [←e,z]
      rfl
    · refine (endTr.load o _ _ (by omega) (by
        intro x hx hq
        simp only [fields,octets] at hx hq
        omega)).trans ?_
      exact w9.load (by omega) (by decide) (by decide)
    · refine (tail2.load o _ _ (by omega) (by
        intro x hx hq
        simp only [fields,octets] at hx hq
        omega)).trans ?_
      exact w1.load (by omega) (by decide) (by decide)
    · refine (tail3.load o _ _ (by omega) (by
        intro x hx hq
        simp only [fields,octets] at hx hq
        omega)).trans ?_
      exact w2.load (by omega) (by decide) (by decide)
    · refine (tail4.load o _ _ (by omega) (by
        intro x hx hq
        simp only [fields,octets] at hx hq
        omega)).trans ?_
      exact w3.load (by omega) (by decide) (by decide)
    · refine (tail5.load o _ _ (by omega) (by
        intro x hx hq
        simp only [fields,octets] at hx hq
        omega)).trans ?_
      exact w4.load (by omega) (by decide) (by decide)
    · refine (tail6.load o _ _ (by omega) (by
        intro x hx hq
        simp only [fields,octets] at hx hq
        omega)).trans ?_
      exact w5.load (by omega) (by decide) (by decide)
    · refine (tail7.load o _ _ (by omega) (by
        intro x hx hq
        simp only [fields,octets] at hx hq
        omega)).trans ?_
      exact w6.load (by omega) (by decide) (by decide)
    · refine (tail8.load o _ _ (by omega) (by
        intro x hx hq
        simp only [fields,octets] at hx hq
        omega)).trans ?_
      exact w7.load (by omega) (by decide) (by decide)

theorem prepareCQ (o : Ordinary r) (env : Env r root) (h : Reached r k root 0x20a0c1)
    (ptr : R r k 4 = sp-136) (bp : R r k 5 = sp-8)
    (lo : stackFloor + 0x100 ≤ sp.toNat) (hi : sp.toNat+8 ≤ 0x1600000) :
    AdminCall r (k+15) root sp false ∧ Trace r k (k+15) (StackPart (sp-8)) := by
  have stackMax := stackFloor_max
  have stackMin := stackFloor_min
  have off8 : (sp-8).toNat = sp.toNat-8 := subNat sp 8 (by omega)
  have off13 : (sp-13).toNat = sp.toNat-13 := subNat sp 13 (by omega)
  have off16 : (sp-16).toNat = sp.toNat-16 := subNat sp 16 (by omega)
  have off21 : (sp-21).toNat = sp.toNat-21 := subNat sp 21 (by omega)
  have off29 : (sp-29).toNat = sp.toNat-29 := subNat sp 29 (by omega)
  have off37 : (sp-37).toNat = sp.toNat-37 := subNat sp 37 (by omega)
  have off45 : (sp-45).toNat = sp.toNat-45 := subNat sp 45 (by omega)
  have off53 : (sp-53).toNat = sp.toNat-53 := subNat sp 53 (by omega)
  have off61 : (sp-61).toNat = sp.toNat-61 := subNat sp 61 (by omega)
  have off69 : (sp-69).toNat = sp.toNat-69 := subNat sp 69 (by omega)
  have off70 : (sp-70).toNat = sp.toNat-70 := subNat sp 70 (by omega)
  have off72 : (sp-72).toNat = sp.toNat-72 := subNat sp 72 (by omega)
  have off144 : (sp-144).toNat = sp.toNat-144 := subNat sp 144 (by omega)
  have w0 := op20a0c1 o h (a := sp-16)
    (by rw [bp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.wr h (by unfold DonePC; decide) _ _ (.inl ⟨by omega,by omega⟩))
  have b1 : R r (k+1) 5 = sp-8 := (w0.regs 5).trans bp
  have w1 := op20a0c9 o w0.dest (a := sp-21)
    (by rw [b1,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.wr w0.dest (by unfold DonePC; decide) _ _ (.inl ⟨by omega,by omega⟩))
  have b2 : R r (k+2) 5 = sp-8 := (w1.regs 5).trans b1
  have w2 := op20a0d1 o w1.dest (a := sp-29)
    (by rw [b2,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.wr w1.dest (by unfold DonePC; decide) _ _ (.inl ⟨by omega,by omega⟩))
  have b3 : R r (k+3) 5 = sp-8 := (w2.regs 5).trans b2
  have w3 := op20a0d9 o w2.dest (a := sp-37)
    (by rw [b3,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.wr w2.dest (by unfold DonePC; decide) _ _ (.inl ⟨by omega,by omega⟩))
  have b4 : R r (k+4) 5 = sp-8 := (w3.regs 5).trans b3
  have w4 := op20a0e1 o w3.dest (a := sp-45)
    (by rw [b4,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.wr w3.dest (by unfold DonePC; decide) _ _ (.inl ⟨by omega,by omega⟩))
  have b5 : R r (k+5) 5 = sp-8 := (w4.regs 5).trans b4
  have w5 := op20a0e9 o w4.dest (a := sp-53)
    (by rw [b5,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.wr w4.dest (by unfold DonePC; decide) _ _ (.inl ⟨by omega,by omega⟩))
  have b6 : R r (k+6) 5 = sp-8 := (w5.regs 5).trans b5
  have w6 := op20a0f1 o w5.dest (a := sp-61)
    (by rw [b6,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.wr w5.dest (by unfold DonePC; decide) _ _ (.inl ⟨by omega,by omega⟩))
  have b7 : R r (k+7) 5 = sp-8 := (w6.regs 5).trans b6
  have w7 := op20a0f9 o w6.dest (a := sp-69)
    (by rw [b7,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.wr w6.dest (by unfold DonePC; decide) _ _ (.inl ⟨by omega,by omega⟩))
  have b8 : R r (k+8) 5 = sp-8 := (w7.regs 5).trans b7
  have w8 := op20a101 o w7.dest (a := sp-72)
    (by rw [b8,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.wr w7.dest (by unfold DonePC; decide) _ _ (.inl ⟨by omega,by omega⟩))
  have b9 : R r (k+9) 5 = sp-8 := (w8.regs 5).trans b8
  have w9 := op20a107 o w8.dest (a := sp-70)
    (by rw [b9,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.wr w8.dest (by unfold DonePC; decide) _ _ (.inl ⟨by omega,by omega⟩))
  have b10 : R r (k+10) 5 = sp-8 := (w9.regs 5).trans b9
  have a := op20a10b o w9.dest
  have b := op20a10f o a.dest
  have d := op20a113 o b.dest
  have f := op20a118 o d.dest
  have ps : R r (k+14) 4 - 8 = sp-144 := by
    rw [f.other 4 (by decide),d.other 4 (by decide),b.other 4 (by decide),a.other 4 (by decide),w9.regs 4,w8.regs 4,w7.regs 4,w6.regs 4,w5.regs 4,w4.regs 4,w3.regs 4,w2.regs 4,w1.regs 4,w0.regs 4,ptr,BitVec.sub_sub]
    rfl
  obtain ⟨c,tc⟩ := op20a11d o f.dest ps
    (env.cell f.dest (by unfold DonePC; decide) _ (by omega) (by omega))
  have endTr := (((a.trace.trans b.trace).trans d.trace).trans f.trace).beforeStep tc
  have tail9 := w9.trace.join endTr
  have tail8 := w8.trace.join tail9
  have tail7 := w7.trace.join tail8
  have tail6 := w6.trace.join tail7
  have tail5 := w5.trace.join tail6
  have tail4 := w4.trace.join tail5
  have tail3 := w3.trace.join tail4
  have tail2 := w2.trace.join tail3
  have tail1 := w1.trace.join tail2
  have tail0 := w0.trace.join tail1
  have tr : Trace r k (k+15) (StackPart (sp-8)) := by
    apply tail0.allow
    intro x hx
    unfold StackPart
    simp only [octets,fields] at hx
    omega
  refine ⟨⟨c.dest,pushPtr c,c.top,?_,?_,?_,?_,?_,lo,hi,?_⟩,tr⟩
  · rw [pushRegs c 5 (by decide),f.other 5 (by decide),d.other 5 (by decide),b.other 5 (by decide),a.other 5 (by decide),b10]
  · rw [pushRegs c 7 (by decide),f.other 7 (by decide),d.other 7 (by decide),b.other 7 (by decide),a.val,b10,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]
    rfl
  · rw [pushRegs c 6 (by decide),f.other 6 (by decide),d.other 6 (by decide),b.val,a.other 5 (by decide),b10,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]
    rfl
  · exact (pushRegs c 2 (by decide)).trans ((f.other 2 (by decide)).trans d.val)
  · exact (pushRegs c 1 (by decide)).trans f.val
  · unfold Command
    simp only [↓reduceIte, Bool.false_eq_true]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · refine (tail9.load o _ _ (by omega) (by
        intro x hx hq
        simp only [fields,octets] at hx hq
        omega)).trans ?_
      exact w8.load (by omega) (by decide) (by decide)
    · refine (endTr.load o _ _ (by omega) (by
        intro x hx hq
        simp only [fields,octets] at hx hq
        omega)).trans ?_
      exact w9.load (by omega) (by decide) (by decide)
    · refine (tail8.load o _ _ (by omega) (by
        intro x hx hq
        simp only [fields,octets] at hx hq
        omega)).trans ?_
      exact w7.load (by omega) (by decide) (by decide)
    · refine (tail7.load o _ _ (by omega) (by
        intro x hx hq
        simp only [fields,octets] at hx hq
        omega)).trans ?_
      exact w6.load (by omega) (by decide) (by decide)
    · refine (tail6.load o _ _ (by omega) (by
        intro x hx hq
        simp only [fields,octets] at hx hq
        omega)).trans ?_
      exact w5.load (by omega) (by decide) (by decide)
    · refine (tail5.load o _ _ (by omega) (by
        intro x hx hq
        simp only [fields,octets] at hx hq
        omega)).trans ?_
      exact w4.load (by omega) (by decide) (by decide)
    · refine (tail4.load o _ _ (by omega) (by
        intro x hx hq
        simp only [fields,octets] at hx hq
        omega)).trans ?_
      exact w3.load (by omega) (by decide) (by decide)
    · refine (tail3.load o _ _ (by omega) (by
        intro x hx hq
        simp only [fields,octets] at hx hq
        omega)).trans ?_
      exact w2.load (by omega) (by decide) (by decide)
    · refine (tail2.load o _ _ (by omega) (by
        intro x hx hq
        simp only [fields,octets] at hx hq
        omega)).trans ?_
      exact w1.load (by omega) (by decide) (by decide)
    · refine (tail1.load o _ _ (by omega) (by
        intro x hx hq
        simp only [fields,octets] at hx hq
        omega)).trans ?_
      have z : D r (k+1) (sp-16) 64 = 0 := w0.load (by omega) (by decide) (by decide)
      have e := X86Proofs.Refine.extractLsb'_memLoad (M r (k+1)) (sp-16) (n := 64)
        24 40 (by decide) (by decide) (by decide)
      rw [show sp-16 + BitVec.ofNat 64 (24/8) = sp-13 by
        simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl] at e
      unfold D at z ⊢
      rw [←e,z]
      rfl

def CompletionMask (sp x : Word) := StackPart sp x ∨ NicSys.Driver x ∨ Dma x ∨ Mmio x

theorem safeTables (o : Ordinary r) (tr : Trace r k l (CompletionMask sp)) :
    Confinement r k l := by
  apply allConfinement o (sp := sp)
  apply tr.allow
  intro x hx
  unfold CompletionMask at hx
  unfold All
  rcases hx with t|t|t|t
  · exact .inl t
  · exact .inr (.inl t)
  · exact .inr (.inr (.inr (.inl t)))
  · exact .inr (.inr (.inr (.inr (.inl t))))

theorem returnedTop (o : Ordinary r) (tr : Trace r k l (CompletionMask sp))
    (c : Caller r k sp ret) : D r l sp 64 = ret := by
  apply tr.top o c.room _ c.top
  intro x hx
  unfold CompletionMask at hx
  unfold All
  rcases hx with t|t|t|t
  · exact .inl t
  · exact .inr (.inl t)
  · exact .inr (.inr (.inr (.inl t)))
  · exact .inr (.inr (.inr (.inr (.inl t))))

theorem destroyAllowed (x : Word) (hx : DestroyMask sp x) : CompletionMask sp x := by
  simp [DestroyMask,AdminIO,fields] at hx
  unfold CompletionMask NicSys.Driver Dma Mmio
  rcases hx with h|h
  · exact .inl h
  right
  omega

theorem adminAllowed {sq : Bool} (call : AdminCall r k root sp sq) (x : Word)
    (hx : AdminMask sp x) : DestroyMask sp x := by
  have stackMin := stackFloor_min
  have lo := call.lo
  have h144 : (sp-144).toNat = sp.toNat-144 := subNat sp 144 (by omega)
  have h136 : (sp-136).toNat = sp.toNat-136 := subNat sp 136 (by omega)
  have h72 : (sp-72).toNat = sp.toNat-72 := subNat sp 72 (by omega)
  have h69 : (sp-69).toNat = sp.toNat-69 := subNat sp 69 (by omega)
  rcases hx with h|h|h|h|h
  · exact .inl ⟨h.1,by have := h.2; omega⟩
  · exact .inl (by unfold StackPart; unfold fields at h; omega)
  · exact .inl (by unfold StackPart; unfold fields at h; omega)
  · exact .inl (by unfold StackPart; unfold fields at h; omega)
  · exact .inr h

def Frozen (r : KernelRun) (k l : Nat) :=
  ∀ j, k ≤ j → j ≤ l → D r j txHead 16 = D r k txHead 16 ∧
    D r j txTail 16 = D r k txTail 16

def AwayTx (x : Word) := ¬ fields txHead 2 x ∧ ¬ fields txTail 2 x

theorem frozenOf (o : Ordinary r) (tr : Trace r k l P) (away : ∀ x, P x → AwayTx x) :
    Frozen r k l := by
  intro j lo hi
  have t : Trace r k j P := ⟨lo,fun i a b => tr.cpu i a (by omega)⟩
  refine ⟨t.load o _ _ (by decide) (fun x hx hp => (away _ hp).1 hx),?_⟩
  exact t.load o _ _ (by decide) (fun x hx hp => (away _ hp).2 hx)

theorem destroyApart (sp x : Word) (hx : DestroyMask sp x) : AwayTx x := by
  simp [DestroyMask,StackPart,AdminIO,fields] at hx
  simp [AwayTx,fields,txHead,txTail]
  omega

def DestroyPath (r : KernelRun) (k l : Nat) (root sp : Word) :=
  AdminCall r (k+18) root sp true ∧
  ∃ j ok, AbiReturn r (k+18) j root (sp-144) 0x20a0bd (boolWord ok) (AdminMask sp) ∧
    if ok then
      AdminCall r (j+17) root sp false ∧
      ∃ t result, AbiReturn r (j+17) t root (sp-144) 0x20a122 (boolWord result) (AdminMask sp) ∧ l = t+3
    else l = j+5

private theorem afterAdmin {sq ok : Bool} (c : AdminCall r k root sp sq)
    (z : AbiReturn r k l root (sp-144) (resume sq) (boolWord ok) (AdminMask sp)) :
    R r l 4 = sp-136 ∧ R r l 5 = sp-8 ∧ Trace r k l (DestroyMask sp) := by
  refine ⟨?_,z.saved.bp.trans c.bp,z.trace.allow (adminAllowed c)⟩
  rw [z.stack,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]
  rfl

private theorem destroyReturn (o : Ordinary r) (env : Env r root) (c : Caller r k sp ret)
    (tr : Trace r k l (DestroyMask sp)) (h : Reached r l root 0x20a122)
    (ptr : R r l 4 = sp-136) :
    Returned r k (l+3) root sp ret (R r (l+3) 0) (DestroyMask sp) := by
  have stackMin := stackFloor_min
  have ⟨lo,hi⟩ := c.room
  have off8 : (sp-8).toNat = sp.toNat-8 := subNat sp 8 (by omega)
  have a := op20a122 o h
  have ps : R r (l+1) 4 = sp-8 := by
    rw [a.val,ptr,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  obtain ⟨b,tb⟩ := op20a129 o a.dest ps (w := D r (l+1) (sp-8) 64)
    ⟨env.cell a.dest (by unfold DonePC; decide) _ (by omega) (by omega),rfl⟩
  have t := (tr.afterStep a.trace).afterStep tb
  have d := op20a12a o b.dest (b.ptr.trans (BitVec.sub_add_cancel sp 8))
    ⟨env.cell b.dest (by unfold DonePC; decide) _ (by omega) hi,
      returnedTop o (t.allow destroyAllowed) c⟩ c.low
  exact ⟨d.dest,t.afterStep d.trace,d.val,rfl⟩

theorem destroy_tx (o : Ordinary r) (env : Env r root) (admin : AdminSubmitCb r root)
    (h : Reached r k root 0x20a050) (c : Caller r k sp ret) :
    ∃ l, Returned r k l root sp ret (R r l 0) (DestroyMask sp) ∧
      DestroyPath r k l root sp ∧ Frozen r k l ∧ Confinement r k l := by
  have stackMin := stackFloor_min
  have lo := env.depth h
  rw [c.ptr] at lo
  have hi := c.room.2
  have off : (sp-8).toNat = sp.toNat-8 := subNat sp 8 (by omega)
  obtain ⟨a,ta⟩ := op20a050 o h (a := sp-8) (by rw [c.ptr])
    (env.cell h (by unfold DonePC; decide) _ (by omega) (by omega))
  have b := op20a051 o a.dest
  have d := op20a054 o b.dest
  have ps : R r (k+3) 4 = sp-136 := by
    rw [d.val,b.other 4 (by decide),pushPtr a,BitVec.sub_sub]; rfl
  obtain ⟨sq,ts⟩ := prepareSQ o env d.dest ps
    (by rw [d.other 5 (by decide),b.val,pushPtr a]) lo hi
  obtain ⟨j,ok,z⟩ := admin.run sq
  obtain ⟨ptr,bp,tz⟩ := afterAdmin sq z
  have lift : ∀ x, StackPart (sp-8) x → DestroyMask sp x :=
    fun _ hx => .inl ⟨hx.1,by have := hx.2; omega⟩
  have pre : Trace r k (k+3) (DestroyMask sp) := by
    apply ((ta.afterStep b.trace).afterStep d.trace).allow
    intro x hx
    left; unfold StackPart; unfold octets at hx; omega
  have tr := (pre.trans (ts.allow lift)).trans tz
  obtain ⟨e,flag⟩ := op20a0bd o z.dest
  have finish (l : Nat) (out : Returned r k l root sp ret (R r l 0) (DestroyMask sp))
      (path : DestroyPath r k l root sp) :=
    And.intro out (And.intro path (And.intro (frozenOf o out.trace (destroyApart sp))
      (safeTables o (out.trace.allow destroyAllowed))))
  cases ok with
  | false =>
    have f := op20a0bf o e.dest true (by rw [flag,z.val]; rfl)
    have out := destroyReturn o env c ((tr.afterStep e.trace).afterStep f.trace) f.dest
      (by rw [f.regs 4,e.regs 4,ptr])
    exact ⟨_,finish _ out ⟨sq,j,false,z,rfl⟩⟩
  | true =>
    have f := op20a0bf o e.dest false (by rw [flag,z.val]; rfl)
    obtain ⟨cq,tc⟩ := prepareCQ o env f.dest (sp := sp)
      (by rw [f.regs 4,e.regs 4,ptr]) (by rw [f.regs 5,e.regs 5,bp]) lo hi
    obtain ⟨t,result,zz⟩ := admin.run cq
    obtain ⟨ptr',_,tt⟩ := afterAdmin cq zz
    have out := destroyReturn o env c
      ((((tr.afterStep e.trace).afterStep f.trace).trans (tc.allow lift)).trans tt) zz.dest ptr'
    exact ⟨_,finish _ out ⟨sq,j,true,z,cq,t,result,zz,rfl⟩⟩

def ValidQueues (r : KernelRun) (k : Nat) :=
  D r k 0x62a9e0 16 = 11

def WaitIO (x : Word) := fields 0x62a9e2 2 x ∨ fields 0x1600000 2 x ∨ fields 0xa800005c 4 x
def StopRest (sp x : Word) := DestroyMask sp x ∨ WaitIO x ∨ Mmio x
def StopMask (sp x : Word) := fields online 4 x ∨ StopRest sp x

theorem stopAllowed (sp x : Word) (hx : StopMask sp x) : CompletionMask sp x := by
  rcases hx with h|h|h
  · right; left; simp [fields,online] at h; unfold NicSys.Driver; omega
  · exact destroyAllowed _ h
  · right
    simp [fields,WaitIO,Mmio] at h
    unfold NicSys.Driver Dma Mmio
    omega

theorem stopApart (sp x : Word) (hx : StopMask sp x) : AwayTx x := by
  rcases hx with h|h|h
  · simp [fields,online] at h; simp [AwayTx,fields,txHead,txTail]; omega
  · exact destroyApart sp x h
  · simp [fields,WaitIO,Mmio] at h; simp [AwayTx,fields,txHead,txTail]; omega

theorem staysDown (o : Ordinary r) (tr : Trace r k l (StopRest sp))
    (down : D r k online 32 = 0) : D r l online 32 = 0 := by
  refine (tr.load o _ _ (by decide) ?_).trans down
  intro x hx h
  simp [fields,online] at hx
  simp [StopRest,DestroyMask,StackPart,AdminIO,WaitIO,fields,Mmio] at h
  omega

structure Stopped (r : KernelRun) (k l : Nat) (root sp ret : Word) : Prop where
  out : Returned r k l root sp ret (R r l 0) (StopMask sp)
  down : D r l online 32 = 0
  frozen : Frozen r k l
  tables : Confinement r k l

def TurnOff (sp x : Word) := StackPart sp x ∨ fields online 4 x

structure StopCaller (r : KernelRun) (k : Nat) (sp ret : Word) : Prop where
  ptr : R r k 4 = sp
  top : D r k sp 64 = ret
  room : stackFloor + 0x20 ≤ sp.toNat ∧ sp.toNat+8 ≤ 0x1600000
  low : ret.toNat < 2^32

theorem stopTop (o : Ordinary r) (tr : Trace r k l (CompletionMask sp))
    (c : StopCaller r k sp ret) : D r l sp 64 = ret := by
  have stackMin := stackFloor_min
  have ⟨lo,hi⟩ := c.room
  refine (tr.load o _ _ hi ?_).trans c.top
  unfold fields CompletionMask StackPart NicSys.Driver Dma Mmio
  omega

structure Halt (r : KernelRun) (k l : Nat) (root sp ret : Word) : Prop where
  caller : StopCaller r k sp ret
  tr : Trace r k l (TurnOff sp)
  ptr : R r l 4 = sp-24
  down : D r l online 32 = 0

theorem stopStart (o : Ordinary r) (env : Env r root) (h : Reached r k root 0x209420)
    (c : StopCaller r k sp ret) (boot : Bool) (test : decide ((R r k 7).setWidth 32 = 0) = boot) :
    Reached r (k+7) root (if boot then 0x209449 else 0x209434) ∧ Halt r k (k+7) root sp ret := by
  have stackMax := stackFloor_max
  have stackMin := stackFloor_min
  have ⟨lo,hi⟩ := c.room
  have off : (sp-8).toNat = sp.toNat-8 := subNat sp 8 (by omega)
  have off16 : (sp-16).toNat = sp.toNat-16 := subNat sp 16 (by omega)
  have off24 : (sp-24).toNat = sp.toNat-24 := subNat sp 24 (by omega)
  obtain ⟨a,ta⟩ := op209420 o h (a := sp-8) (by rw [c.ptr])
    (env.cell h (by unfold DonePC; decide) _ (by omega) (by omega))
  have b := op209421 o a.dest
  obtain ⟨x,tx⟩ := op209424 o b.dest (a := sp-16)
    (by rw [b.other 4 (by decide),pushPtr a,BitVec.sub_sub]; rfl)
    (env.cell b.dest (by unfold DonePC; decide) _ (by omega) (by omega))
  obtain ⟨y,ty⟩ := op209425 o x.dest (a := sp-24)
    (by rw [pushPtr x,BitVec.sub_sub]; rfl)
    (env.cell x.dest (by unfold DonePC; decide) _ (by omega) (by omega))
  have d := op209426 o y.dest rfl (env.wr y.dest (by unfold DonePC; decide) _ _ (by unfold Region; decide))
  obtain ⟨e,flag⟩ := op209430 o d.dest
  have f := op209432 o e.dest boot (by
    rw [flag,d.regs 7,pushRegs y 7 (by decide),pushRegs x 7 (by decide),b.other 7 (by decide),
      pushRegs a 7 (by decide),BitVec.and_self,test])
  refine ⟨f.dest,c,?_,?_,?_⟩
  · apply ((((((ta.afterStep b.trace).join tx).join ty).join d.trace).afterStep e.trace).afterStep f.trace).allow
    intro z hz
    rcases hz with t|t
    · left; unfold StackPart; simp only [octets] at t; omega
    · exact .inr t
  · rw [f.regs 4,e.regs 4,d.regs 4,pushPtr y]
  · exact (noLoad (e.trace.trans f.trace) o _ _ (by decide)).trans (d.load (by decide) (by decide) (by decide))

theorem Halt.extend (o : Ordinary r) (h : Halt r k l root sp ret)
    (tr : Trace r l u noneAt) (ps : R r u 4 = R r l 4) : Halt r k u root sp ret :=
  ⟨h.caller,h.tr.afterStep tr,ps.trans h.ptr,(noLoad tr o _ _ (by decide)).trans h.down⟩

theorem Halt.toMask (h : Halt r k l root sp ret) : Trace r k l (StopMask sp) :=
  h.tr.allow fun _ hx => hx.elim (fun s => .inr (.inl (.inl s))) Or.inl

theorem Halt.finish (o : Ordinary r) (h : Halt r k l root sp ret)
    (out : Returned r l u root sp ret (R r u 0) (StopRest sp)) : Stopped r k u root sp ret := by
  have back : Returned r k u root sp ret (R r u 0) (StopMask sp) :=
    (out.allow (fun _ => Or.inr)).prepend h.toMask
  exact ⟨back,staysDown o out.trace h.down,frozenOf o back.trace (stopApart sp),
    safeTables o (back.trace.allow (stopAllowed sp))⟩

private theorem stopPop (o : Ordinary r) (env : Env r root) (h : Reached r k root 0x20947b)
    (ptr : R r k 4 = sp-24) (room : stackFloor + 0x20 ≤ sp.toNat ∧ sp.toNat+8 ≤ 0x1600000)
    (top : D r k sp 64 = ret) (low : ret.toNat < 2^32) :
    Returned r k (k+4) root sp ret (R r (k+4) 0) noneAt := by
  have stackMin := stackFloor_min
  have ⟨lo,hi⟩ := room
  have off8 : (sp-8).toNat = sp.toNat-8 := subNat sp 8 (by omega)
  have off16 : (sp-16).toNat = sp.toNat-16 := subNat sp 16 (by omega)
  have a := op20947b o h
  have p16 : R r (k+1) 4 = sp-16 := by
    rw [a.val,ptr,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  obtain ⟨b,tb⟩ := op20947f o a.dest p16
    (show Contains (M r (k+1)) (sp-16) (D r (k+1) (sp-16) 64) from
      ⟨env.cell a.dest (by unfold DonePC; decide) _ (by omega) (by omega),rfl⟩)
  have p8 : R r (k+2) 4 = sp-8 := by
    exact b.ptr.trans (by rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
  obtain ⟨c,tc⟩ := op209480 o b.dest p8
    (show Contains (M r (k+2)) (sp-8) (D r (k+2) (sp-8) 64) from
      ⟨env.cell b.dest (by unfold DonePC; decide) _ (by omega) (by omega),rfl⟩)
  have pos : R r (k+3) 4 = sp := c.ptr.trans (BitVec.sub_add_cancel _ _)
  have pre := (a.trace.trans tb).trans tc
  have d := op209481 o c.dest pos
    ⟨env.cell c.dest (by unfold DonePC; decide) _ (by omega) hi,(noLoad pre o sp 64 hi).trans top⟩ low
  exact ⟨d.dest,pre.trans d.trace,d.val,rfl⟩

private theorem stopTail (o : Ordinary r) (env : Env r root) (h : Reached r k root 0x20943e)
    (ptr : R r k 4 = sp-24) (room : stackFloor + 0x20 ≤ sp.toNat ∧ sp.toNat+8 ≤ 0x1600000) :
    Reached r (k+4) root 0x20a050 ∧ Trace r k (k+4) noneAt ∧ R r (k+4) 4 = sp := by
  have stackMin := stackFloor_min
  have ⟨lo,hi⟩ := room
  have off8 : (sp-8).toNat = sp.toNat-8 := subNat sp 8 (by omega)
  have off16 : (sp-16).toNat = sp.toNat-16 := subNat sp 16 (by omega)
  have a := op20943e o h
  have p16 : R r (k+1) 4 = sp-16 := by
    rw [a.val,ptr,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  obtain ⟨b,tb⟩ := op209442 o a.dest p16
    (show Contains (M r (k+1)) (sp-16) (D r (k+1) (sp-16) 64) from
      ⟨env.cell a.dest (by unfold DonePC; decide) _ (by omega) (by omega),rfl⟩)
  have p8 : R r (k+2) 4 = sp-8 := by
    exact b.ptr.trans (by rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
  obtain ⟨c,tc⟩ := op209443 o b.dest p8
    (show Contains (M r (k+2)) (sp-8) (D r (k+2) (sp-8) 64) from
      ⟨env.cell b.dest (by unfold DonePC; decide) _ (by omega) (by omega),rfl⟩)
  have pos : R r (k+3) 4 = sp := c.ptr.trans (BitVec.sub_add_cancel _ _)
  have pre := (a.trace.trans tb).trans tc
  have d := op209444 o c.dest
  exact ⟨d.dest,pre.trans d.trace,(d.regs 4).trans pos⟩

private theorem queueChecks (o : Ordinary r) (env : Env r root) (h : Reached r k root 0x209434) :
    (ValidQueues r k ∧ Reached r (k+2) root 0x20943e ∧ Trace r k (k+2) noneAt ∧ R r (k+2) 4 = R r k 4) ∨
    (¬ValidQueues r k ∧ Reached r (k+2) root 0x20947b ∧ Trace r k (k+2) noneAt ∧ R r (k+2) 4 = R r k 4) := by
  obtain ⟨a,fa⟩ := op209434 o h rfl (env.live h (by unfold DonePC; decide) _ _ (by unfold Region; decide)) rfl
  by_cases x : D r k 0x62a9e0 16 = 11
  · have b := op20943c o a.dest false (by rw [cc,fa,cmpNE,x]; decide)
    exact .inl ⟨x,b.dest,a.trace.trans b.trace,(b.regs 4).trans (a.regs 4)⟩
  · have b := op20943c o a.dest true (by rw [cc,fa,cmpNE]; exact decide_eq_true x)
    exact .inr ⟨x,b.dest,a.trace.trans b.trace,(b.regs 4).trans (a.regs 4)⟩

def Retired (r : KernelRun) (k l : Nat) (root sp : Word) :=
  (ValidQueues r k ∧ DestroyPath r (k+13) l root sp) ∨
  (¬ValidQueues r k ∧ Trace r k l (TurnOff sp))

theorem stop_device_fault (o : Ordinary r) (env : Env r root) (admin : AdminSubmitCb r root)
    (h : Reached r k root 0x209420) (c : StopCaller r k sp ret) (tx : (R r k 7).setWidth 32 ≠ 0) :
    ∃ l, Stopped r k l root sp ret ∧ Retired r k l root sp := by
  have stackMin := stackFloor_min
  obtain ⟨a,halt⟩ := stopStart o env h c false (decide_eq_false tx)
  have same : ValidQueues r (k+7) ↔ ValidQueues r k := by
    unfold ValidQueues
    rw [halt.tr.load o 0x62a9e0 16 (by decide) (by simp [TurnOff,StackPart,fields,online]; omega)]
  rcases queueChecks o env a with ⟨ok,b,t,ps⟩|⟨bad,b,t,ps⟩
  · have hh := halt.extend o t ps
    have ⟨_,hi⟩ := c.room
    obtain ⟨f,front,ps'⟩ := stopTail o env b hh.ptr c.room
    have pre := hh.toMask.afterStep front
    have deep : stackFloor + 0x100 ≤ sp.toNat := by rw [←ps']; exact env.depth f
    obtain ⟨l,z,path,_,_⟩ := destroy_tx o env admin f (sp := sp) (ret := ret)
      ⟨ps',stopTop o (pre.allow (stopAllowed sp)) c,⟨by omega,hi⟩,c.low⟩
    exact ⟨l,hh.finish o ((z.allow (fun _ => Or.inl)).prepend front.free),.inl ⟨same.mp ok,path⟩⟩
  · have hh := halt.extend o t ps
    have z := stopPop o env b hh.ptr c.room (stopTop o (hh.toMask.allow (stopAllowed sp)) c) c.low
    exact ⟨_,hh.finish o (z.allow (fun _ h => False.elim h)),.inr ⟨bad ∘ same.mpr,hh.tr.afterStep z.trace⟩⟩

def KeepsTxBuffers (r : KernelRun) (k l : Nat) :=
  ∀ j, k ≤ j → j < l → ∃ out, Device.memory r.env (before r j) = some out ∧
    ∀ x : Word, 0x1620000 ≤ x.toNat → x.toNat < 0x1630000 → out[x]? = (M r j)[x]?

theorem txBuffers (hi : sp.toNat + 8 ≤ 0x1600000)
    (tr : Trace r k l (fun x => StopMask sp x ∨ NicSys.Driver x)) : KeepsTxBuffers r k l := by
  intro j lo up
  obtain ⟨out,step,frame⟩ := tr.processorFrame j lo up
  refine ⟨out,step,?_⟩
  intro x low high
  apply frame x
  simp [StopMask,StopRest,DestroyMask,StackPart,AdminIO,WaitIO,fields,online,Mmio,NicSys.Driver]
  omega

theorem Stopped.buffers (c : StopCaller r k sp ret) (z : Stopped r k l root sp ret) :
    KeepsTxBuffers r k l :=
  txBuffers c.room.2 (z.out.trace.allow fun _ h => .inl h)

end JobChannel.HTTPS.Agent.Low.NicDone
