import Harness.Proofs.RamfsStamp

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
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
namespace RamfsMut
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open Channel
variable {r : KernelRun} {k l : Nat} {root ret sp p q a : Word} {P : Word → Prop}

open Code
variable {v : View}

namespace BootFS
variable {m m' : Ram} {d : Nat}

def KeepsTop (m m' : Ram) (sp : Word) :=
  ∀ d ≤ 64, memLoad m' (down sp d) 64 = memLoad m (down sp d) 64

theorem KeepsTop.trans {m'' : Ram} (f : KeepsTop m m' sp) (g : KeepsTop m' m'' sp) :
    KeepsTop m m'' sp := fun d h => (g d h).trans (f d h)

theorem KeepsTop.store {n : Nat} {x : BitVec n} (room : Room (r.state k).cpu.external sp)
    (off : a.toNat+n/8 ≤ 0x1200000 ∨ a.toNat+n/8 + 64 ≤ sp.toNat) :
    KeepsTop m (memStore m a x) sp := by
  intro d h
  have := room.addr d (by omega); have := room.hi; have := room.lo
  exact awayLoad (by omega) (by omega) (.inr (by omega))

theorem KeepsTop.frame (f : KeepsTop m m' sp) (saved : frameInit r k sp ret m) :
    frameInit r k sp ret m' := by
  unfold frameInit at *
  apply saved.move
  intro j hj
  simp only [List.length_cons,List.length_nil] at hj
  exact f _ (by omega)

theorem sameStore {n : Nat} {x : BitVec n} (h : Room (r.state k).cpu.external sp) (hd : d ≤ 96)
    (size : n/8 ≤ d) :
    sameArea m (memStore m (down sp d) x) 0x20d000 0x629980 := by
  have := h.addr d hd; have := h.lo; have := h.hi
  exact sameArea.store (by omega) (.inr (by omega))

theorem readLocal {n : Nat} {x : BitVec n} (h : Room (r.state k).cpu.external sp)
    {a b : Nat} (ha : a ≤ 96) (hb : b ≤ 96) (size : n/8 ≤ b)
    (disj : b+8 ≤ a ∨ a+n/8 ≤ b) :
    memLoad (memStore m (down sp b) x) (down sp a) 64 = memLoad m (down sp a) 64 := by
  have := h.addr a ha; have := h.addr b hb; have := h.hi
  exact awayLoad (by omega) (by omega) (by omega)

theorem zextXor (x : Word) : ((x.setWidth 32 ^^^ x.setWidth 32).setWidth 64) = 0 := by
  rw [BitVec.xor_self]; rfl

theorem unknownStore (m : Ram) (sp : Word) (d : Nat) (v : Word) :
    memStore m (down sp d - 8) v = memStore m (down sp (d+8)) v := by
  rw [show down sp d - 8 = down sp (d+8) from down_sub sp d 8]

theorem offs (sp : Word) (d : Nat) : down sp 8 + (-num d) = down sp (8+d) :=
  down_disp sp 8 d

theorem strideEq (i : Slot) : stride i = num (8296*i.val) := by
  apply BitVec.eq_of_toNat_eq
  rw [stride_val,num_val _ (by have := i.isLt; omega)]

private theorem test203871 (s : Segment r k l root P v) (x : Word) (eq : v.g 12 = x) :
    (i203871.step (i20386e.step v)).pc = (if (!(x &&& x == 0)) then 0x2038df else 0x203873) := by
  have _ := s.reach
  subst x; rfl

private theorem test2038e2 (s : Segment r k l root P v) (x : Word) (eq : v.g 12 = x) :
    (i2038e2.step (i2038df.step v)).pc = (if (x &&& x == 0) then 0x203902 else 0x2038e4) := by
  have _ := s.reach
  subst x; rfl

private theorem test203905 (s : Segment r k l root P v) (x : Word) (eq : v.g 2 = x) :
    (i203905.step (i203902.step v)).pc = (if ((x &&& x).msb) then 0x203b50 else 0x20390b) := by
  have _ := s.reach
  subst x; rfl

private theorem test203941 (s : Segment r k l root P v) (x : Word) (eq : v.g 15 = x) :
    (i203941.step (i20393e.step v)).pc = (if (!(x &&& x == 0)) then 0x2039af else 0x203943) := by
  have _ := s.reach
  subst x; rfl

private theorem test2039b2 (s : Segment r k l root P v) (x : Word) (eq : v.g 15 = x) :
    (i2039b2.step (i2039af.step v)).pc = (if (x &&& x == 0) then 0x2039d4 else 0x2039b4) := by
  have _ := s.reach
  subst x; rfl

private theorem test2039da (s : Segment r k l root P v) (x : Word) (eq : v.g 6 = x) :
    (i2039da.step (i2039d7.step v)).pc = (if ((x &&& x).msb) then 0x203b50 else 0x2039e0) := by
  have _ := s.reach
  subst x; rfl

private theorem test203a21 (s : Segment r k l root P v) (x : Word) (eq : v.g 15 = x) :
    (i203a21.step (i203a1e.step v)).pc = (if (!(x &&& x == 0)) then 0x203a9f else 0x203a23) := by
  have _ := s.reach
  subst x; rfl

private theorem test203aa2 (s : Segment r k l root P v) (x : Word) (eq : v.g 15 = x) :
    (i203aa2.step (i203a9f.step v)).pc = (if (x &&& x == 0) then 0x203ac8 else 0x203aa4) := by
  have _ := s.reach
  subst x; rfl

private theorem test203acf (s : Segment r k l root P v) (x : Word) (eq : v.g 0 = x) :
    (i203acf.step (i203acc.step v)).pc = (if ((x &&& x).msb) then 0x203b50 else 0x203ad1) := by
  have _ := s.reach
  subst x; rfl

theorem init0 {check : Slot → Word → Prop} (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (abi : ClearABI r root)
    (s : Path r k l root sp noneMask v) (pc : v.pc = 0x203801)
    (ptr : v.g 4 = down sp 72) (bp : v.g 5 = down sp 8)
    (saved : frameInit r k sp ret v.ram) (z : Progress v.ram 0 check)
    (arg : v.g 7 = reg (stage r k) 7) :
    ∃ u w, Path r k u root sp noneMask w ∧ w.pc = 0x203853 ∧
      w.g 4 = down sp 72 ∧ w.g 5 = down sp 8 ∧ frameInit r k sp ret w.ram ∧
      Progress w.ram 1 check ∧ memLoad w.ram (down sp 64) 64 = reg (stage r k) 7 := by
  have s := s.castReg 4 (down sp 72) ptr
  have s := s.castReg 5 (down sp 8) bp
  have same := sameArea.refl v.ram 0x20d000 0x629980
  have here := s.room room
  have s := s.castReg 7 (reg (stage r k) 7) arg
  have s := s.next o i203801 pc (by change WritableBytes _ (down sp 8 + (-num 56)) 8 _; rw [offs]; exact (s.room room).write 64 8 (by decide) (by decide))
  let mm := memStore v.ram (down sp 64) (reg (stage r k) 7)
  have s := s.castRam mm (congrArg (fun a : Word => memStore v.ram a (reg (stage r k) 7)) (offs sp 56))
  have same := same.trans (sameStore (x := (reg (stage r k) 7)) room (d := 64) (by decide) (by decide))
  have saved : frameInit r k sp ret mm := Spills.localStore saved here (d := 64) (b := (reg (stage r k) 7)) (by decide) (by simp)
  have len : memLoad mm (down sp 64) 64 = reg (stage r k) 7 := memLoad_memStore _ _ (by decide) (by decide) _
  have s := s.next o i203805 rfl trivial
  have s := s.next o i20380a rfl trivial
  have s := s.next o i20380f rfl trivial
  have s := s.castReg 6 0 (zextXor (v.g 6))
  have s := s.next o i203811 rfl ((s.room room).push 72 (by decide) rfl)
  have s := s.castReg 4 (down sp 80) (down_sub sp 72 8)
  have s := s.castRam (memStore mm (down sp 80) (0x203816#64)) (unknownStore mm sp 72 0x203816)
  have same := same.trans (sameStore (x := 0x203816#64) room (d := 80) (by decide) (by decide))
  obtain ⟨u,s,sp',keep,clear,fr,top⟩ := clearCall o room abi 0 0x203816 (by decide) s rfl rfl
    (memLoad_memStore _ _ (by decide) (by decide) _) rfl rfl rfl
  have left := (restrict same 0x222ae0 0x222ae0 (by decide) (by decide)).trans
    (capArea (i := 0) fr _ _ (by decide) (by decide) (by decide))
  have right := (restrict same 0x224b48 0x629300 (by decide) (by decide)).trans
    (capArea (i := 0) fr _ _ (by decide) (by decide) (by decide))
  have top : KeepsTop mm (r.state u).cpu.external sp := by
    intro d hd
    exact (top d hd).trans (readLocal room (by omega) (by decide) (by decide) (by omega))
  have s := s.castReg 4 (down sp 72) sp'
  have s := s.castReg 5 (down sp 8) (keep 5 (by unfold callee; decide) (by decide))
  have s := s.next o i203816 rfl (s.writeFS room 0x222ae0 8 (by decide) (by decide))
  have s := s.next o i203821 rfl (s.writeFS room 0x222af0 8 (by decide) (by decide))
  have s := s.next o i20382c rfl trivial
  have s := s.next o i203836 rfl (s.writeFS room 0x222af8 8 (by decide) (by decide))
  have s := s.next o i20383d rfl (s.writeFS room 0x4292e0 8 (by decide) (by decide))
  have s := s.next o i203848 rfl (s.writeFS room 0x4292e8 8 (by decide) (by decide))
  have s := s.castRam (stamp0 (r.state u).cpu.external) rfl
  have top := top.trans (KeepsTop.store (a := 0x222ae0) (x := 0x1#64) room (.inl (by decide)))
  have top := top.trans (KeepsTop.store (a := 0x222af0) (x := 0x41ed#64) room (.inl (by decide)))
  have top := top.trans (KeepsTop.store (a := 0x222af8) (x := 0x100000000#64) room (.inl (by decide)))
  have top := top.trans (KeepsTop.store (a := 0x4292e0) (x := 0x2#64) room (.inl (by decide)))
  have top := top.trans (KeepsTop.store (a := 0x4292e8) (x := 0x0#64) room (.inl (by decide)))
  exact ⟨_,_,s,rfl,rfl,rfl,top.frame saved,make0 z clear left right (Outside.refl _ _ _),(top _ (by decide)).trans len⟩

theorem init1 {check : Slot → Word → Prop} (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (abi : ClearABI r root) (lit : Literals (r.state k).cpu.external)
    (s : Path r k l root sp noneMask v) (pc : v.pc = 0x203853)
    (ptr : v.g 4 = down sp 72) (bp : v.g 5 = down sp 8)
    (saved : frameInit r k sp ret v.ram) (z : Progress v.ram 1 check)
    (len : memLoad v.ram (down sp 64) 64 = reg (stage r k) 7) :
    ∃ u w, Path r k u root sp noneMask w ∧ w.pc = 0x20390b ∧
      w.g 4 = down sp 72 ∧ w.g 5 = down sp 8 ∧ frameInit r k sp ret w.ram ∧
      Progress w.ram 2 check ∧ memLoad w.ram (down sp 64) 64 = reg (stage r k) 7 ∧ w.g 2 = 1 := by
  have s := s.castReg 4 (down sp 72) ptr
  have s := s.castReg 5 (down sp 8) bp
  have same := sameArea.refl v.ram 0x20d000 0x629980
  have here := s.room room
  let mm := v.ram
  have s := s.next o i203853 pc trivial
  have s := s.next o i203858 rfl trivial
  have s := s.next o i20385e rfl trivial
  have s := s.next o i203860 rfl trivial
  have s := s.castReg 13 (8296) (strideEq 1)
  have s := s.next o i203867 rfl (by change Readable _ ((8296 : Word) + 0x222ae0) 8; rw [show ((8296 : Word) + 0x222ae0) = 2247496 by decide]; exact s.readLow room 0x224b48 8 (by decide) (by decide))
  have s := s.castReg 12 (memLoad mm 2247496 64) (congrArg (fun a => memLoad mm a 64) (show ((8296 : Word) + 0x222ae0) = 2247496 by decide))
  have id1 : memLoad mm 0x224b48 64 = 0 :=
    (same.load _ _ (by decide) (by decide) (by decide)).trans (z.free 1 (by decide) (by decide))
  have s := s.castReg 12 0 id1
  have jump203871 := test203871 s 0 rfl
  have s := s.next o i20386e rfl trivial
  have s := s.next o i203871 rfl rfl
  have s := s.next o i203873 (jump203871.trans (show _ = (0x203873 : Word) by decide)) trivial
  have s := s.castReg 14 2247496 (show ((8296 : Word) + 0x222ae0) = 2247496 by decide)
  have s := s.next o i20387a rfl trivial
  have s := s.next o i20387f rfl trivial
  have s := s.next o i203882 rfl trivial
  have s := s.castReg 6 0 (zextXor (v.g 6))
  have s := s.next o i203884 rfl ((s.room room).push 72 (by decide) rfl)
  have s := s.castReg 4 (down sp 80) (down_sub sp 72 8)
  have s := s.castRam (memStore mm (down sp 80) (0x203889#64)) (unknownStore mm sp 72 0x203889)
  have same := same.trans (sameStore (x := 0x203889#64) room (d := 80) (by decide) (by decide))
  obtain ⟨u,s,sp',keep,clear,fr,top⟩ := clearCall o room abi 1 0x203889 (by decide) s rfl rfl
    (memLoad_memStore _ _ (by decide) (by decide) _) rfl rfl rfl
  have left := (restrict same 0x222ae0 0x224b48 (by decide) (by decide)).trans
    (capArea (i := 1) fr _ _ (by decide) (by decide) (by decide))
  have right := (restrict same 0x226bb0 0x629300 (by decide) (by decide)).trans
    (capArea (i := 1) fr _ _ (by decide) (by decide) (by decide))
  have top : KeepsTop mm (r.state u).cpu.external sp := by
    intro d hd
    exact (top d hd).trans (readLocal room (by omega) (by decide) (by decide) (by omega))
  have s := s.castReg 4 (down sp 72) sp'
  have s := s.castReg 5 (down sp 8) (keep 5 (by unfold callee; decide) (by decide))
  have s := s.castReg 3 0x1 (keep 3 (by unfold callee; decide) (by decide))
  have s := s.castReg 12 0x0 (keep 12 (by unfold callee; decide) (by decide))
  have s := s.castReg 15 0x224b70 (keep 15 (by unfold callee; decide) (by decide))
  have s := s.castReg 13 0x2068 (keep 13 (by unfold callee; decide) (by decide))
  have s := s.castReg 14 0x224b48 (keep 14 (by unfold callee; decide) (by decide))
  have next : memLoad (r.state u).cpu.external 0x4292e0 64 = 2 :=
    (right.load _ _ (by decide) (by decide) (by decide)).trans (z.next (by decide))
  have s := s.next o i203889 rfl (s.readLow room 0x4292e0 8 (by decide) (by decide))
  have s := s.castReg 0 (2) (next)
  have s := s.next o i203890 rfl (by change WritableBytes _ ((2247496 : Word) + 0) 8 _; rw [show ((2247496 : Word) + 0) = 2247496 by decide]; exact s.writeFS room 0x224b48 8 (by decide) (by decide))
  have s := s.castRam (memStore (r.state u).cpu.external 2247496 (2#64)) (congrArg (fun a => memStore (r.state u).cpu.external a (2#64)) (show ((2247496 : Word) + 0) = 2247496 by decide))
  have s := s.next o i203893 rfl trivial
  have s := s.next o i203896 rfl (s.writeFS room 0x4292e0 8 (by decide) (by decide))
  have s := s.next o i20389d rfl (by change WritableBytes _ ((8296 : Word) + 2239216) 8 _; rw [show ((8296 : Word) + 2239216) = 2247512 by decide]; exact s.writeFS room 0x224b58 8 (by decide) (by decide))
  have s := s.castRam (memStore (memStore (memStore (r.state u).cpu.external 2247496 (2#64)) 4362976 (3#64)) 2247512 (16877#64)) (congrArg (fun a => memStore (memStore (memStore (r.state u).cpu.external 2247496 (2#64)) 4362976 (3#64)) a (16877#64)) (show ((8296 : Word) + 2239216) = 2247512 by decide))
  have s := s.next o i2038a8 rfl trivial
  have s := s.next o i2038b2 rfl (by change WritableBytes _ ((8296 : Word) + 2239224) 8 _; rw [show ((8296 : Word) + 2239224) = 2247520 by decide]; exact s.writeFS room 0x224b60 8 (by decide) (by decide))
  have s := s.castRam (memStore (memStore (memStore (memStore (r.state u).cpu.external 2247496 (2#64)) 4362976 (3#64)) 2247512 (16877#64)) 2247520 (4294967296#64)) (congrArg (fun a => memStore (memStore (memStore (memStore (r.state u).cpu.external 2247496 (2#64)) 4362976 (3#64)) 2247512 (16877#64)) a (4294967296#64)) (show ((8296 : Word) + 2239224) = 2247520 by decide))
  have s := s.next o i2038b9 rfl trivial
  have s := s.next o i2038bb rfl trivial
  have s := s.castRam (stamp1 (r.state u).cpu.external) rfl
  have top := top.trans (KeepsTop.store (a := 0x224b48) (x := 0x2#64) room (.inl (by decide)))
  have top := top.trans (KeepsTop.store (a := 0x4292e0) (x := 0x3#64) room (.inl (by decide)))
  have top := top.trans (KeepsTop.store (a := 0x224b58) (x := 0x41ed#64) room (.inl (by decide)))
  have top := top.trans (KeepsTop.store (a := 0x224b60) (x := 0x100000000#64) room (.inl (by decide)))
  obtain ⟨_,w,s,pc,bx,st,bp,flag,names⟩ := name1 o room lit s rfl (zextXor 0x100000000) rfl rfl
  have made := make1 z clear left right names
  have top : KeepsTop mm w.ram sp := top.trans (by
    intro d hd
    have := room.lo; have := room.hi; have := room.addr d (by omega)
    exact names.load _ _ (by omega) (.inr (by omega)))
  have s := s.castReg 3 1 bx
  have s := s.castReg 4 (down sp 72) st
  have s := s.castReg 5 (down sp 8) bp
  have s := s.castReg 12 0 flag
  have s := s.next o i2038dc pc trivial
  have jump2038e2 := test2038e2 s 0 rfl
  have s := s.next o i2038df rfl trivial
  have s := s.next o i2038e2 rfl rfl
  have jump203905 := test203905 s 1 rfl
  have s := s.next o i203902 (jump2038e2.trans (show _ = (0x203902 : Word) by decide)) trivial
  have s := s.next o i203905 rfl rfl
  exact ⟨_,_,s,(jump203905.trans (show _ = (0x20390b : Word) by decide)),rfl,rfl,top.frame saved,made,(top _ (by decide)).trans len,rfl⟩

theorem init2 {check : Slot → Word → Prop} (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (abi : ClearABI r root) (lit : Literals (r.state k).cpu.external)
    (s : Path r k l root sp noneMask v) (pc : v.pc = 0x20390b)
    (ptr : v.g 4 = down sp 72) (bp : v.g 5 = down sp 8)
    (saved : frameInit r k sp ret v.ram) (z : Progress v.ram 2 check)
    (len : memLoad v.ram (down sp 64) 64 = reg (stage r k) 7) (pr : v.g 2 = 1) :
    ∃ u w, Path r k u root sp noneMask w ∧ w.pc = 0x2039e0 ∧
      w.g 4 = down sp 72 ∧ w.g 5 = down sp 8 ∧ frameInit r k sp ret w.ram ∧
      Progress w.ram 3 check ∧ memLoad w.ram (down sp 64) 64 = reg (stage r k) 7 ∧ w.g 6 = 2 := by
  have s := s.castReg 4 (down sp 72) ptr
  have s := s.castReg 5 (down sp 8) bp
  have same := sameArea.refl v.ram 0x20d000 0x629980
  have here := s.room room
  have s := s.castReg 2 1 pr
  have s := s.next o i20390b pc trivial
  have s := s.next o i203912 rfl (s.readLow room 0x4292e0 8 (by decide) (by decide))
  have s := s.next o i20391a rfl rfl
  have pc := s.branch 0x203920 (by
    change (if condHolds 4 (cmpSpec (memLoad v.ram 0x4292e0 64) (0xffffffffffffffff#64))
      then 0x2039d7 else 0x203920) = _
    rw [z.next (by decide),condHolds_4,cmpSpec_ZF]; decide)
  have s := s.next o i203920 pc trivial
  have s := s.next o i203925 rfl trivial
  have s := s.next o i20392b rfl (by change WritableBytes _ (down sp 8 + (-num 48)) 8 _; rw [offs]; exact (s.room room).write 56 8 (by decide) (by decide))
  let mm := memStore v.ram (down sp 56) (1#64)
  have s := s.castRam mm (congrArg (fun a : Word => memStore v.ram a (1#64)) (offs sp 48))
  have same := same.trans (sameStore (x := (1#64)) room (d := 56) (by decide) (by decide))
  have saved : frameInit r k sp ret mm := Spills.localStore saved here (d := 56) (b := (1#64)) (by decide) (by simp)
  have len : memLoad mm (down sp 64) 64 = reg (stage r k) 7 :=
    (readLocal (a := 64) (b := 56) (x := (1#64)) room (by decide) (by decide) (by decide) (by decide)).trans len
  have par : memLoad mm (down sp 56) 64 = 1 := memLoad_memStore _ _ (by decide) (by decide) _
  have s := s.next o i20392f rfl trivial
  have s := s.next o i203930 rfl trivial
  have s := s.castReg 13 (8296) (strideEq 1)
  have s := s.next o i203937 rfl (by change Readable _ ((8296 : Word) + 0x222ae0) 8; rw [show ((8296 : Word) + 0x222ae0) = 2247496 by decide]; exact s.readLow room 0x224b48 8 (by decide) (by decide))
  have s := s.castReg 15 (memLoad mm 2247496 64) (congrArg (fun a => memLoad mm a 64) (show ((8296 : Word) + 0x222ae0) = 2247496 by decide))
  have id1 : memLoad mm 0x224b48 64 = 2 :=
    (same.load _ _ (by decide) (by decide) (by decide)).trans ((z.ready 1 (by decide)).hdr.1)
  have s := s.castReg 15 2 id1
  have jump203941 := test203941 s 2 rfl
  have s := s.next o i20393e rfl trivial
  have s := s.next o i203941 rfl rfl
  have jump2039b2 := test2039b2 s 2 rfl
  have s := s.next o i2039af (jump203941.trans (show _ = (0x2039af : Word) by decide)) trivial
  have s := s.next o i2039b2 rfl rfl
  have s := s.next o i2039b4 (jump2039b2.trans (show _ = (0x2039b4 : Word) by decide)) trivial
  have s := s.next o i2039b7 rfl trivial
  have s := s.next o i2039be rfl trivial
  have s := s.next o i2039c5 rfl rfl
  have s := s.next o i203930 (by change ((if (!(condHolds 4 (cmpSpec (2#64) (256#64)))) then 0x203930 else 0x2039cb) : Word) = (0x203930 : Word); decide) trivial
  have s := s.castReg 13 (16592) (strideEq 2)
  have s := s.next o i203937 rfl (by change Readable _ ((16592 : Word) + 0x222ae0) 8; rw [show ((16592 : Word) + 0x222ae0) = 2255792 by decide]; exact s.readLow room 0x226bb0 8 (by decide) (by decide))
  have s := s.castReg 15 (memLoad mm 2255792 64) (congrArg (fun a => memLoad mm a 64) (show ((16592 : Word) + 0x222ae0) = 2255792 by decide))
  have id2 : memLoad mm 0x226bb0 64 = 0 :=
    (same.load _ _ (by decide) (by decide) (by decide)).trans (z.free 2 (by decide) (by decide))
  have s := s.castReg 15 0 id2
  have jump203941 := test203941 s 0 rfl
  have s := s.next o i20393e rfl trivial
  have s := s.next o i203941 rfl rfl
  have s := s.next o i203943 (jump203941.trans (show _ = (0x203943 : Word) by decide)) trivial
  have s := s.castReg 14 2255792 (show ((16592 : Word) + 0x222ae0) = 2255792 by decide)
  have s := s.next o i20394a rfl trivial
  have s := s.next o i20394f rfl trivial
  have s := s.next o i203952 rfl trivial
  have s := s.castReg 6 0 (zextXor 0xffffffffffffffe4)
  have s := s.next o i203954 rfl ((s.room room).push 72 (by decide) rfl)
  have s := s.castReg 4 (down sp 80) (down_sub sp 72 8)
  have s := s.castRam (memStore mm (down sp 80) (0x203959#64)) (unknownStore mm sp 72 0x203959)
  have same := same.trans (sameStore (x := 0x203959#64) room (d := 80) (by decide) (by decide))
  obtain ⟨u,s,sp',keep,clear,fr,top⟩ := clearCall o room abi 2 0x203959 (by decide) s rfl rfl
    (memLoad_memStore _ _ (by decide) (by decide) _) rfl rfl rfl
  have left := (restrict same 0x222ae0 0x226bb0 (by decide) (by decide)).trans
    (capArea (i := 2) fr _ _ (by decide) (by decide) (by decide))
  have right := (restrict same 0x228c18 0x629300 (by decide) (by decide)).trans
    (capArea (i := 2) fr _ _ (by decide) (by decide) (by decide))
  have top : KeepsTop mm (r.state u).cpu.external sp := by
    intro d hd
    exact (top d hd).trans (readLocal room (by omega) (by decide) (by decide) (by omega))
  have s := s.castReg 4 (down sp 72) sp'
  have s := s.castReg 5 (down sp 8) (keep 5 (by unfold callee; decide) (by decide))
  have s := s.castReg 3 0x2 (keep 3 (by unfold callee; decide) (by decide))
  have s := s.castReg 15 0x0 (keep 15 (by unfold callee; decide) (by decide))
  have s := s.castReg 12 0x226bd8 (keep 12 (by unfold callee; decide) (by decide))
  have s := s.castReg 13 0x40d0 (keep 13 (by unfold callee; decide) (by decide))
  have s := s.castReg 14 0x226bb0 (keep 14 (by unfold callee; decide) (by decide))
  have next : memLoad (r.state u).cpu.external 0x4292e0 64 = 3 :=
    (right.load _ _ (by decide) (by decide) (by decide)).trans (z.next (by decide))
  have s := s.next o i203959 rfl (by change Readable _ (down sp 8 + (-num 48)) 8; rw [offs]; exact (s.room room).read 56 8 (by decide) (by decide))
  have s := s.castReg 2 (1) (by change memLoad (r.state u).cpu.external (down sp 8 + (-num 48)) 64 = _; rw [offs]; exact (top 56 (by decide)).trans par)
  have s := s.next o i20395d rfl (s.readLow room 0x4292e0 8 (by decide) (by decide))
  have s := s.castReg 0 (3) (next)
  have s := s.next o i203964 rfl (by change WritableBytes _ ((2255792 : Word) + 0) 8 _; rw [show ((2255792 : Word) + 0) = 2255792 by decide]; exact s.writeFS room 0x226bb0 8 (by decide) (by decide))
  have s := s.castRam (memStore (r.state u).cpu.external 2255792 (3#64)) (congrArg (fun a => memStore (r.state u).cpu.external a (3#64)) (show ((2255792 : Word) + 0) = 2255792 by decide))
  have s := s.next o i203967 rfl trivial
  have s := s.next o i20396a rfl (s.writeFS room 0x4292e0 8 (by decide) (by decide))
  have s := s.next o i203971 rfl (by change WritableBytes _ ((16592 : Word) + 2239216) 8 _; rw [show ((16592 : Word) + 2239216) = 2255808 by decide]; exact s.writeFS room 0x226bc0 8 (by decide) (by decide))
  have s := s.castRam (memStore (memStore (memStore (r.state u).cpu.external 2255792 (3#64)) 4362976 (4#64)) 2255808 (33024#64)) (congrArg (fun a => memStore (memStore (memStore (r.state u).cpu.external 2255792 (3#64)) 4362976 (4#64)) a (33024#64)) (show ((16592 : Word) + 2239216) = 2255808 by decide))
  have s := s.next o i20397c rfl (by change WritableBytes _ ((16592 : Word) + 2239224) 4 _; rw [show ((16592 : Word) + 2239224) = 2255816 by decide]; exact s.writeFS room 0x226bc8 4 (by decide) (by decide))
  have s := s.castRam (memStore (memStore (memStore (memStore (r.state u).cpu.external 2255792 (3#64)) 4362976 (4#64)) 2255808 (33024#64)) 2255816 (1#32)) (congrArg (fun a => memStore (memStore (memStore (memStore (r.state u).cpu.external 2255792 (3#64)) 4362976 (4#64)) 2255808 (33024#64)) a (1#32)) (show ((16592 : Word) + 2239224) = 2255816 by decide))
  have s := s.next o i203983 rfl (by change WritableBytes _ ((16592 : Word) + 2239228) 4 _; rw [show ((16592 : Word) + 2239228) = 2255820 by decide]; exact s.writeFS room 0x226bcc 4 (by decide) (by decide))
  have s := s.castRam (memStore (memStore (memStore (memStore (memStore (r.state u).cpu.external 2255792 (3#64)) 4362976 (4#64)) 2255808 (33024#64)) 2255816 (1#32)) 2255820 (1#32)) (congrArg (fun a => memStore (memStore (memStore (memStore (memStore (r.state u).cpu.external 2255792 (3#64)) 4362976 (4#64)) 2255808 (33024#64)) 2255816 (1#32)) a (1#32)) (show ((16592 : Word) + 2239228) = 2255820 by decide))
  have s := s.next o i20398e rfl trivial
  have s := s.castRam (stamp2 (r.state u).cpu.external) rfl
  have top := top.trans (KeepsTop.store (a := 0x226bb0) (x := 0x3#64) room (.inl (by decide)))
  have top := top.trans (KeepsTop.store (a := 0x4292e0) (x := 0x4#64) room (.inl (by decide)))
  have top := top.trans (KeepsTop.store (a := 0x226bc0) (x := 0x8100#64) room (.inl (by decide)))
  have top := top.trans (KeepsTop.store (a := 0x226bc8) (x := 0x1#32) room (.inl (by decide)))
  have top := top.trans (KeepsTop.store (a := 0x226bcc) (x := 0x1#32) room (.inl (by decide)))
  obtain ⟨_,w,s,pc,bx,st,bp,flag,names⟩ := name2 o room lit s rfl (zextXor 4) rfl rfl
  have made := make2 z clear left right names
  have top : KeepsTop mm w.ram sp := top.trans (by
    intro d hd
    have := room.lo; have := room.hi; have := room.addr d (by omega)
    exact names.load _ _ (by omega) (.inr (by omega)))
  have s := s.castReg 3 2 bx
  have s := s.castReg 4 (down sp 72) st
  have s := s.castReg 5 (down sp 8) bp
  have s := s.castReg 15 0 flag
  have s := s.next o i2039ac pc trivial
  have jump2039b2 := test2039b2 s 0 rfl
  have s := s.next o i2039af rfl trivial
  have s := s.next o i2039b2 rfl rfl
  have s := s.next o i2039d4 (jump2039b2.trans (show _ = (0x2039d4 : Word) by decide)) trivial
  have jump2039da := test2039da s 2 rfl
  have s := s.next o i2039d7 rfl trivial
  have s := s.next o i2039da rfl rfl
  exact ⟨_,_,s,(jump2039da.trans (show _ = (0x2039e0 : Word) by decide)),rfl,rfl,top.frame saved,made,(top _ (by decide)).trans len,rfl⟩

theorem init3 {check : Slot → Word → Prop} (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (abi : ClearABI r root) (lit : Literals (r.state k).cpu.external)
    (s : Path r k l root sp noneMask v) (pc : v.pc = 0x2039e0)
    (ptr : v.g 4 = down sp 72) (bp : v.g 5 = down sp 8)
    (saved : frameInit r k sp ret v.ram) (z : Progress v.ram 3 check)
    (len : memLoad v.ram (down sp 64) 64 = reg (stage r k) 7) (pr : v.g 6 = 2) :
    ∃ u w, Path r k u root sp noneMask w ∧ w.pc = 0x203ad1 ∧
      w.g 4 = down sp 72 ∧ w.g 5 = down sp 8 ∧ frameInit r k sp ret w.ram ∧
      Progress w.ram 4 check ∧ memLoad w.ram (down sp 64) 64 = reg (stage r k) 7 ∧ w.g 6 = 2 ∧ w.g 0 = 3 := by
  have s := s.castReg 4 (down sp 72) ptr
  have s := s.castReg 5 (down sp 8) bp
  have same := sameArea.refl v.ram 0x20d000 0x629980
  have here := s.room room
  have s := s.castReg 6 2 pr
  have s := s.next o i2039e0 pc trivial
  have s := s.next o i2039e7 rfl (s.readLow room 0x4292e0 8 (by decide) (by decide))
  have s := s.next o i2039ef rfl rfl
  have pc := s.branch 0x2039f5 (by
    change (if condHolds 4 (cmpSpec (memLoad v.ram 0x4292e0 64) (0xffffffffffffffff#64))
      then 0x203acc else 0x2039f5) = _
    rw [z.next (by decide),condHolds_4,cmpSpec_ZF]; decide)
  have s := s.next o i2039f5 pc (by change WritableBytes _ (down sp 8 + (-num 48)) 8 _; rw [offs]; exact (s.room room).write 56 8 (by decide) (by decide))
  let mm := memStore v.ram (down sp 56) (2#64)
  have s := s.castRam mm (congrArg (fun a : Word => memStore v.ram a (2#64)) (offs sp 48))
  have same := same.trans (sameStore (x := (2#64)) room (d := 56) (by decide) (by decide))
  have saved : frameInit r k sp ret mm := Spills.localStore saved here (d := 56) (b := (2#64)) (by decide) (by simp)
  have len : memLoad mm (down sp 64) 64 = reg (stage r k) 7 :=
    (readLocal (a := 64) (b := 56) (x := (2#64)) room (by decide) (by decide) (by decide) (by decide)).trans len
  have par : memLoad mm (down sp 56) 64 = 2 := memLoad_memStore _ _ (by decide) (by decide) _
  have s := s.next o i2039f9 rfl trivial
  have s := s.next o i2039fe rfl trivial
  have s := s.next o i203a04 rfl trivial
  have s := s.next o i203a10 rfl trivial
  have s := s.castReg 13 (8296) (strideEq 1)
  have s := s.next o i203a17 rfl (by change Readable _ ((8296 : Word) + 0x222ae0) 8; rw [show ((8296 : Word) + 0x222ae0) = 2247496 by decide]; exact s.readLow room 0x224b48 8 (by decide) (by decide))
  have s := s.castReg 15 (memLoad mm 2247496 64) (congrArg (fun a => memLoad mm a 64) (show ((8296 : Word) + 0x222ae0) = 2247496 by decide))
  have id1 : memLoad mm 0x224b48 64 = 2 :=
    (same.load _ _ (by decide) (by decide) (by decide)).trans ((z.ready 1 (by decide)).hdr.1)
  have s := s.castReg 15 2 id1
  have jump203a21 := test203a21 s 2 rfl
  have s := s.next o i203a1e rfl trivial
  have s := s.next o i203a21 rfl rfl
  have jump203aa2 := test203aa2 s 2 rfl
  have s := s.next o i203a9f (jump203a21.trans (show _ = (0x203a9f : Word) by decide)) trivial
  have s := s.next o i203aa2 rfl rfl
  have s := s.next o i203aa4 (jump203aa2.trans (show _ = (0x203aa4 : Word) by decide)) trivial
  have s := s.next o i203aa7 rfl trivial
  have s := s.next o i203aae rfl trivial
  have s := s.next o i203ab5 rfl rfl
  have s := s.next o i203a10 (by change ((if (!(condHolds 4 (cmpSpec (2#64) (256#64)))) then 0x203a10 else 0x203abb) : Word) = (0x203a10 : Word); decide) trivial
  have s := s.castReg 13 (16592) (strideEq 2)
  have s := s.next o i203a17 rfl (by change Readable _ ((16592 : Word) + 0x222ae0) 8; rw [show ((16592 : Word) + 0x222ae0) = 2255792 by decide]; exact s.readLow room 0x226bb0 8 (by decide) (by decide))
  have s := s.castReg 15 (memLoad mm 2255792 64) (congrArg (fun a => memLoad mm a 64) (show ((16592 : Word) + 0x222ae0) = 2255792 by decide))
  have id2 : memLoad mm 0x226bb0 64 = 3 :=
    (same.load _ _ (by decide) (by decide) (by decide)).trans ((z.ready 2 (by decide)).hdr.1)
  have s := s.castReg 15 3 id2
  have jump203a21 := test203a21 s 3 rfl
  have s := s.next o i203a1e rfl trivial
  have s := s.next o i203a21 rfl rfl
  have jump203aa2 := test203aa2 s 3 rfl
  have s := s.next o i203a9f (jump203a21.trans (show _ = (0x203a9f : Word) by decide)) trivial
  have s := s.next o i203aa2 rfl rfl
  have s := s.next o i203aa4 (jump203aa2.trans (show _ = (0x203aa4 : Word) by decide)) trivial
  have s := s.next o i203aa7 rfl trivial
  have s := s.next o i203aae rfl trivial
  have s := s.next o i203ab5 rfl rfl
  have s := s.next o i203a10 (by change ((if (!(condHolds 4 (cmpSpec (3#64) (256#64)))) then 0x203a10 else 0x203abb) : Word) = (0x203a10 : Word); decide) trivial
  have s := s.castReg 13 (24888) (strideEq 3)
  have s := s.next o i203a17 rfl (by change Readable _ ((24888 : Word) + 0x222ae0) 8; rw [show ((24888 : Word) + 0x222ae0) = 2264088 by decide]; exact s.readLow room 0x228c18 8 (by decide) (by decide))
  have s := s.castReg 15 (memLoad mm 2264088 64) (congrArg (fun a => memLoad mm a 64) (show ((24888 : Word) + 0x222ae0) = 2264088 by decide))
  have id3 : memLoad mm 0x228c18 64 = 0 :=
    (same.load _ _ (by decide) (by decide) (by decide)).trans (z.free 3 (by decide) (by decide))
  have s := s.castReg 15 0 id3
  have jump203a21 := test203a21 s 0 rfl
  have s := s.next o i203a1e rfl trivial
  have s := s.next o i203a21 rfl rfl
  have s := s.next o i203a23 (jump203a21.trans (show _ = (0x203a23 : Word) by decide)) trivial
  have s := s.castReg 14 2264088 (show ((24888 : Word) + 0x222ae0) = 2264088 by decide)
  have s := s.next o i203a2a rfl trivial
  have s := s.next o i203a2f rfl trivial
  have s := s.next o i203a32 rfl trivial
  have s := s.castReg 6 0 (zextXor 2)
  have s := s.next o i203a34 rfl ((s.room room).push 72 (by decide) rfl)
  have s := s.castReg 4 (down sp 80) (down_sub sp 72 8)
  have s := s.castRam (memStore mm (down sp 80) (0x203a39#64)) (unknownStore mm sp 72 0x203a39)
  have same := same.trans (sameStore (x := 0x203a39#64) room (d := 80) (by decide) (by decide))
  obtain ⟨u,s,sp',keep,clear,fr,top⟩ := clearCall o room abi 3 0x203a39 (by decide) s rfl rfl
    (memLoad_memStore _ _ (by decide) (by decide) _) rfl rfl rfl
  have left := (restrict same 0x222ae0 0x228c18 (by decide) (by decide)).trans
    (capArea (i := 3) fr _ _ (by decide) (by decide) (by decide))
  have right := (restrict same 0x22ac80 0x629300 (by decide) (by decide)).trans
    (capArea (i := 3) fr _ _ (by decide) (by decide) (by decide))
  have top : KeepsTop mm (r.state u).cpu.external sp := by
    intro d hd
    exact (top d hd).trans (readLocal room (by omega) (by decide) (by decide) (by omega))
  have s := s.castReg 4 (down sp 72) sp'
  have s := s.castReg 5 (down sp 8) (keep 5 (by unfold callee; decide) (by decide))
  have s := s.castReg 3 0x3 (keep 3 (by unfold callee; decide) (by decide))
  have s := s.castReg 15 0x0 (keep 15 (by unfold callee; decide) (by decide))
  have s := s.castReg 12 0x228c40 (keep 12 (by unfold callee; decide) (by decide))
  have s := s.castReg 13 0x6138 (keep 13 (by unfold callee; decide) (by decide))
  have s := s.castReg 14 0x228c18 (keep 14 (by unfold callee; decide) (by decide))
  have next : memLoad (r.state u).cpu.external 0x4292e0 64 = 4 :=
    (right.load _ _ (by decide) (by decide) (by decide)).trans (z.next (by decide))
  have s := s.next o i203a39 rfl (s.readLow room 0x4292e0 8 (by decide) (by decide))
  have s := s.castReg 0 (4) (next)
  have s := s.next o i203a40 rfl (by change WritableBytes _ ((2264088 : Word) + 0) 8 _; rw [show ((2264088 : Word) + 0) = 2264088 by decide]; exact s.writeFS room 0x228c18 8 (by decide) (by decide))
  have s := s.castRam (memStore (r.state u).cpu.external 2264088 (4#64)) (congrArg (fun a => memStore (r.state u).cpu.external a (4#64)) (show ((2264088 : Word) + 0) = 2264088 by decide))
  have s := s.next o i203a43 rfl trivial
  have s := s.next o i203a46 rfl (s.writeFS room 0x4292e0 8 (by decide) (by decide))
  have s := s.next o i203a4d rfl trivial
  have s := s.next o i203a57 rfl (by change WritableBytes _ ((24888 : Word) + 2239216) 8 _; rw [show ((24888 : Word) + 2239216) = 2264104 by decide]; exact s.writeFS room 0x228c28 8 (by decide) (by decide))
  have s := s.castRam (memStore (memStore (memStore (r.state u).cpu.external 2264088 (4#64)) 4362976 (5#64)) 2264104 (8589951469#64)) (congrArg (fun a => memStore (memStore (memStore (r.state u).cpu.external 2264088 (4#64)) 4362976 (5#64)) a (8589951469#64)) (show ((24888 : Word) + 2239216) = 2264104 by decide))
  have s := s.next o i203a5e rfl trivial
  have s := s.next o i203a68 rfl (by change WritableBytes _ ((24888 : Word) + 2239224) 8 _; rw [show ((24888 : Word) + 2239224) = 2264112 by decide]; exact s.writeFS room 0x228c30 8 (by decide) (by decide))
  have s := s.castRam (memStore (memStore (memStore (memStore (r.state u).cpu.external 2264088 (4#64)) 4362976 (5#64)) 2264104 (8589951469#64)) 2264112 (4294967296#64)) (congrArg (fun a => memStore (memStore (memStore (memStore (r.state u).cpu.external 2264088 (4#64)) 4362976 (5#64)) 2264104 (8589951469#64)) a (4294967296#64)) (show ((24888 : Word) + 2239224) = 2264112 by decide))
  have s := s.next o i203a6f rfl trivial
  have s := s.next o i203a71 rfl trivial
  have s := s.castRam (stamp3 (r.state u).cpu.external) rfl
  have top := top.trans (KeepsTop.store (a := 0x228c18) (x := 0x4#64) room (.inl (by decide)))
  have top := top.trans (KeepsTop.store (a := 0x4292e0) (x := 0x5#64) room (.inl (by decide)))
  have top := top.trans (KeepsTop.store (a := 0x228c28) (x := 0x2000041ed#64) room (.inl (by decide)))
  have top := top.trans (KeepsTop.store (a := 0x228c30) (x := 0x100000000#64) room (.inl (by decide)))
  obtain ⟨_,w,s,pc,bx,st,bp,flag,names⟩ := name3 o room lit s rfl (zextXor 0x100000000) rfl rfl
  have made := make3 z clear left right names
  have top : KeepsTop mm w.ram sp := top.trans (by
    intro d hd
    have := room.lo; have := room.hi; have := room.addr d (by omega)
    exact names.load _ _ (by omega) (.inr (by omega)))
  have s := s.castReg 3 3 bx
  have s := s.castReg 4 (down sp 72) st
  have s := s.castReg 5 (down sp 8) bp
  have s := s.castReg 15 0 flag
  have s := s.next o i203a9c pc trivial
  have jump203aa2 := test203aa2 s 0 rfl
  have s := s.next o i203a9f rfl trivial
  have s := s.next o i203aa2 rfl rfl
  have s := s.next o i203ac8 (jump203aa2.trans (show _ = (0x203ac8 : Word) by decide)) (by change Readable _ (down sp 8 + (-num 48)) 8; rw [offs]; exact (s.room room).read 56 8 (by decide) (by decide))
  have s := s.castReg 6 (2) (by change memLoad w.ram (down sp 8 + (-num 48)) 64 = _; rw [offs]; exact (top 56 (by decide)).trans par)
  have jump203acf := test203acf s 3 rfl
  have s := s.next o i203acc rfl trivial
  have s := s.next o i203acf rfl rfl
  exact ⟨_,_,s,(jump203acf.trans (show _ = (0x203ad1 : Word) by decide)),rfl,rfl,top.frame saved,made,(top _ (by decide)).trans len,rfl,rfl⟩

end BootFS

end RamfsMut
end JobChannel.HTTPS.Agent.Low
