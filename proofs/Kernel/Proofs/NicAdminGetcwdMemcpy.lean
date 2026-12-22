import Kernel.Proofs.NicAdminGetcwdLoopSites
import Kernel.Proofs.PrepCopyBus
import Kernel.Proofs.HighCopySlotSites
import Kernel.Proofs.ProcessRunFpCopy

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false

macro "mcpy_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (slot_avoid_step $site with [$facts,*]
   all_goals try direct_regs [Form.store8X,Form.store8,Direct.Form.read8,Direct.Form.rom8,
     Direct.Form.nop2,Direct.Form.cmp64,Direct.Form.inc64,$facts,*]))

theorem protectedVar {a : Addr} {n : Nat} {v : BitVec n}
    (mac : Separate a (n/8) 0x62a9c6 6) (flag : Separate a (n/8) 0x62a9d8 4)
    (lo : 0x222ae0 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x1a00000) :
    Avoids SysTransition.History.Protected (Write.store a v).journal := by
  have h := SlotModel.LoaderBoundary.protectedStore (v := v) mac flag lo hi
  refine ⟨h.1,?_⟩
  rintro p b mem (orig | files)
  · exact h.2 p b mem orig
  obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff a p v b).mp mem
  have upper := (Registry.file_bounds files).2
  rw [addr_sum _ _ (by omega)] at upper
  omega

abbrev MCaller (d a : Addr) (n : Nat) (x : View) :=
  PrepCopy.Bus.Caller 0x123fea0 0x204f4b d a n x

abbrev MLoop (x : View) (d a : Addr) (n : Nat) :=
  PrepCopy.Bus.Invariant x 0x123fea0 d a n

theorem memcpy_test (af : Bool) (u : Addr) : condHolds 4#4 (testSpec af u u) = (u == 0) :=
  Direct.Form.test_equal _ _

theorem memcpy_test' (af : Bool) (u : Addr) : condHolds 4 (testSpec af u u) = (u == 0) :=
  Direct.Form.test_equal _ _

theorem memcpyEntry {d a : Addr} {n : Nat} {x : View} (h : MCaller d a n x) (bound : n < 2^64) :
    SysTransition.History.Safe.Proof (5 + PrepCopy.Bus.setup n) x (MLoop x d a n 0) := by
  have sp : x.regs[4] = 0x123fea8 := h.sp.trans rfl
  have init := PrepCopy.Progress.start x.ram 0x123fea0 d a x.regs[5] n false h.spill
  by_cases he : n = 0
  · subst he
    change SysTransition.History.Safe.Proof 5 x _
    apply AvoidCert.atPc h.pc
    slot_avoid_step (stamp _ _ SlotModel.PrepCopy.Bus.ip206e60 rfl sameMx) with [sp]
    · slot_guard [sp]
    · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
    slot_avoid_step (stamp _ _ SlotModel.PrepCopy.Bus.ip206e61 rfl sameMx) with [sp]
    slot_avoid_step (stamp _ _ SlotModel.PrepCopy.Bus.ip206e64 rfl sameMx) with [h.arg]
    slot_avoid_step (stamp _ _ SlotModel.PrepCopy.Bus.ip206e67 rfl sameMx) with [h.len]
    refine AvoidCert.jcc (stamp _ _ SlotModel.PrepCopy.Bus.ip206e6a rfl sameMx)
      0x206e80 0x206e6c (by decide +kernel) rfl (by decide) rfl ?_
    all_goals try direct_normalize
    apply AvoidCert.done
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · simp [memcpy_test,PrepCopy.next,bump]
    · simp
    · simp
    · simp [h.len]
    · simp
    · intro j hj keep
      simp at keep
      obtain ⟨ne,_,_,sp',bp,_⟩ := keep
      simp [Ne.symm ne,Ne.symm sp',Ne.symm bp]
    · simpa [sp] using init
  · have ne := PrepCopy.bump_ne bound he
    rw [PrepCopy.Bus.setup,ite_eq_right he]
    apply AvoidCert.atPc h.pc
    slot_avoid_step (stamp _ _ SlotModel.PrepCopy.Bus.ip206e60 rfl sameMx) with [sp]
    · slot_guard [sp]
    · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
    slot_avoid_step (stamp _ _ SlotModel.PrepCopy.Bus.ip206e61 rfl sameMx) with [sp]
    slot_avoid_step (stamp _ _ SlotModel.PrepCopy.Bus.ip206e64 rfl sameMx) with [h.arg]
    slot_avoid_step (stamp _ _ SlotModel.PrepCopy.Bus.ip206e67 rfl sameMx) with [h.len]
    refine AvoidCert.jcc (stamp _ _ SlotModel.PrepCopy.Bus.ip206e6a rfl sameMx)
      0x206e80 0x206e6c (by decide +kernel) rfl (by decide) rfl ?_
    refine AvoidCert.atPc (pc := 0x206e6c) ?ip ?go
    case ip =>
      simp only [StatusFlags.ofRFLAGS_store]
      try simp only [memcpy_test]
      try simp only [memcpy_test']
      simpa using ne
    case go =>
    slot_avoid_step (stamp _ _ SlotModel.PrepCopy.Bus.ip206e6c rfl sameMx) with []
    mcpy_step (stamp _ _ SlotModel.PrepCopy.Bus.ip206e6e rfl sameMx) with []
    all_goals try direct_normalize
    all_goals try trivial
    apply AvoidCert.done
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · simp [PrepCopy.next,Ne.symm he]
    · simp
    · simp [he,bump]
    · simp [h.len]
    · simp
    · intro j hj keep
      simp at keep
      obtain ⟨na,nc,_,sp',bp,_⟩ := keep
      simp [Ne.symm na,Ne.symm nc,Ne.symm sp',Ne.symm bp]
    · simpa [sp] using init

theorem memcpyCycle {d a : Addr} {n i : Nat} {x y : View} (h : MCaller d a n x)
    (inp : n ≠ 0 → Inside Inputs a n)
    (dlo : 0x222ae0 ≤ d.toNat) (dhi : d.toNat + n ≤ 0x62a9c6)
    (hi : i < n) (l : MLoop x d a n i y) :
    SysTransition.History.Safe.Proof 5 y (MLoop x d a n (i+1)) := by
  have pc : y.pc = 0x206e70 := l.pc.trans (by simp [PrepCopy.next,Nat.ne_of_lt hi])
  have arg : y.regs[6] = a := (l.regs 6 (by decide) (by decide)).trans h.src
  have idx : y.regs[1] = bump i := l.idx.trans (ite_eq_right (by omega))
  have len : y.regs[2] = bump n := l.len
  have di : (d+bump i).toNat = d.toNat + i := by
    rw [show bump i = BitVec.ofNat 64 i from rfl,addr_sum _ _ (by omega)]
  have write : Inside Workspace (d+bump i) 1 :=
    ⟨by rw [di]; omega,by rw [di]; omega,fun p lo hi' => .inl ⟨by rw [di] at lo; omega,by rw [di] at hi'; omega⟩⟩
  have rd : Inside Inputs (a+bump i) 1 := (inp (by omega)).sub i 1 hi
  have avoid (v : BitVec 8) : Avoids SysTransition.History.Protected (Write.store (d+bump i) v).journal :=
    protectedVar (by unfold Separate; simp only [di,BitVec.reduceToNat]; omega)
      (by unfold Separate; simp only [di,BitVec.reduceToNat]; omega)
      (by rw [di]; omega) (by rw [di]; omega)
  obtain ⟨hd,ha,disj⟩ := h.buffers (by omega)
  have ord : PrepCopy.Ordered false d a n := by
    simp only [PrepCopy.Ordered,Bool.false_eq_true,ite_false]
    omega
  have st := l.mem.step hd ha ord hi (i := i) rfl
  apply AvoidCert.atPc pc
  mcpy_step (stamp _ _ SlotModel.PrepCopy.Bus.ip206e70 rfl sameMx) with [arg,idx]
  · exact rd
  mcpy_step (stamp _ _ SlotModel.PrepCopy.Bus.ip206e74 rfl sameMx) with [l.ptr,idx]
  · exact write
  · exact avoid _
  slot_avoid_step (stamp _ _ SlotModel.PrepCopy.Bus.ip206e78 rfl sameMx) with
    [idx,Direct.Form.inc_value,bump_next]
  slot_avoid_step (stamp _ _ SlotModel.PrepCopy.Bus.ip206e7b rfl sameMx) with [len,bump_next]
  refine AvoidCert.atPc (pc := 0x206e7e) ?ipj ?goj
  case ipj => first | rfl | (direct_normalize; rfl) | simp
  case goj =>
  refine AvoidCert.jcc (stamp _ _ SlotModel.PrepCopy.Bus.ip206e7e rfl sameMx)
    0x206e70 0x206e80 (by decide +kernel) rfl (by decide) rfl ?_
  all_goals try direct_normalize
  apply AvoidCert.done
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact PrepCopy.forward_branch _ _ hi (by omega)
  · simp [l.ptr]
  · simp [show n ≠ 0 by omega]
  · simp [len]
  · simp [l.sp]
  · intro j hj keep
    have nc : 1 ≠ j := fun e => keep (by simp [e])
    have di' : 7 ≠ j := fun e => keep (by simp [e])
    simp [nc,di']
    exact l.regs j hj keep
  · exact st

theorem memcpyRestore {d a : Addr} {n : Nat} {x y : View} (h : MCaller d a n x)
    (l : MLoop x d a n n y) :
    SysTransition.History.Safe.Proof 2 y (PrepCopy.Bus.Post 0x123fea0 0x204f4b d a n x) := by
  obtain ⟨old,get⟩ := PrepCopy.readback h.stack h.disjoint h.fetch l
  have pc : y.pc = 0x206e80 := l.pc.trans (by simp [PrepCopy.next])
  have sp := l.sp
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ SlotModel.PrepCopy.Bus.ip206e80 rfl sameMx) with [sp,old]
  · slot_guard [sp]
  refine AvoidCert.retTo (stamp _ _ SlotModel.PrepCopy.Bus.ip206e81 rfl sameMx)
    0x204f4b (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · first | exact get | simpa [sp] using get
  apply AvoidCert.done
  have fin := PrepCopy.finish (ret := 0x204f4b) l (by decide) old
  rw [sp] at fin
  simpa [View.put,View.sp,View.reg] using fin

theorem memcpyGetcwd {d a : Addr} {n : Nat} {x : View} (h : MCaller d a n x)
    (inp : n ≠ 0 → Inside Inputs a n)
    (dlo : 0x222ae0 ≤ d.toNat) (dhi : d.toNat + n ≤ 0x62a9c6) :
    SysTransition.History.Safe.Proof (PrepCopy.Bus.cost n) x
      (PrepCopy.Bus.Post 0x123fea0 0x204f4b d a n x) := by
  have bound : n < 2^64 := by omega
  refine (memcpyEntry h bound).bind fun _ start => ?_
  refine (AvoidCert.iterate (I := fun t y => MLoop x d a n t y) (limit := n) (cost := 5)
    (fun hi l => memcpyCycle h inp dlo dhi hi l) n (by omega) start).bind fun _ done => ?_
  exact memcpyRestore h done

end Kernel.Proofs.Direct.SlotModel.ProcessRun
