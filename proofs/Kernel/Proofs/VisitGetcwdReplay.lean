import Kernel.Proofs.AssemblyVisitSeek
import Kernel.Proofs.FamilyFilesLeaf
import Kernel.Proofs.NicAdminGetcwdSubReplied
import Kernel.Proofs.NicAdminGetcwdRootBad
import Kernel.Proofs.NicAdminGetcwdLoopFrame
import Kernel.Proofs.UserAllocRunMunmapBody

namespace Kernel.Proofs.Direct.SlotModel.VisitGetcwd
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.SlotModel.ProcessRun
open Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

namespace Checked
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked Safe.routeGetcwd
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked Safe.tail2084f8
slot_driver_checked_in Kernel.Proofs.Direct.RunGuardCold.Fresh
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked routedGetcwd
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked getcwdDenied
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked getcwdNoEnt
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked getcwdFrame
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked getcwdRootCall
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked getcwdUnwind
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked getcwdRootBad
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked getcwdRootEinval
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked getcwdCopiedTail
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked getcwdCopiedReturn
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked tailCall
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked tailEinval
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked subdirSetup
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked memcpyEntry
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked memcpyRestore
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked levelStart
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked levelFit
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked levelNoFit
slot_driver_checked_in Kernel.Proofs.Direct.NicAdmin.Strnlen
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked start
slot_driver_checked_in Kernel.Proofs.Direct.NicAdmin.Strnlen
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked Loop.step
slot_driver_checked_in Kernel.Proofs.Direct.NicAdmin.Strnlen
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked Loop.found
slot_driver_checked_in Kernel.Proofs.Direct.NicAdmin.Strnlen
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked Loop.last
slot_driver_checked_in Kernel.Proofs.Direct.NicAdmin.Strnlen
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked strnlen_short
slot_driver_checked_in Kernel.Proofs.Direct.NicAdmin.Strnlen
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked strnlen_full

theorem strnlen_cost (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram)
    (sp : rs[4] = 0x123fea8) (bound : rs[6] = 60)
    (name : Inside Inputs rs[7] 60) (low : rs[7].toNat + 60 ≤ 0x1220000)
    (ret : memLoad m 0x123fea8 64 = 0x204f24) {L : Nat} (len : NameLen m rs[7] L) :
    SysTransition.Driver.Checked.Safe.Proof (strnlenCost L) ⟨0x206ff0,rs,fl,m⟩
      (NicAdmin.Strnlen.Done rs m L) := by
  obtain ⟨le,nz,zero⟩ := len
  unfold strnlenCost
  by_cases short : L < 60
  · rw [ite_eq_left short]
    exact Checked.strnlen_short rs fl m sp bound name low ret L short nz (zero short)
  · rw [ite_eq_right short]
    have eq : L = 60 := by omega
    subst eq
    exact Checked.strnlen_full rs fl m sp bound name low ret nz

theorem pathStore {a : Addr} {v : BitVec 8}
    (lo : 0x629300 ≤ a.toNat) (hi : a.toNat < 0x629400) :
    Avoids SysTransition.Driver.Protected (Write.store a v).journal :=
  SysTransition.Driver.protectedStore
    (protectedVar (by unfold Separate; simp only [BitVec.reduceToNat]; omega)
      (by unfold Separate; simp only [BitVec.reduceToNat]; omega) (by omega) (by omega))
    (by omega) (.inl (by omega))

theorem slash {c : BitVec 32} {pos : Addr} {L : Nat} {v : View} (h : AfterCopy c pos L v) :
    Avoids SysTransition.Driver.Protected (Write.store (slashAddr pos L) (0x2f : BitVec 8)).journal :=
  pathStore (by rw [(levelBounds h).1]; have := h.fit; omega)
    (by rw [(levelBounds h).1]; have := h.lpos; omega)

theorem memcpyCycle {d a : Addr} {n i : Nat} {x y : View} (h : MCaller d a n x)
    (inp : n ≠ 0 → Inside Inputs a n)
    (dlo : 0x629300 ≤ d.toNat) (dhi : d.toNat + n ≤ 0x629400)
    (hi : i < n) (l : MLoop x d a n i y) :
    SysTransition.Driver.Checked.Safe.Proof 5 y (MLoop x d a n (i+1)) := by
  have pc : y.pc = 0x206e70 := l.pc.trans (by simp [PrepCopy.next,Nat.ne_of_lt hi])
  have arg : y.regs[6] = a := (l.regs 6 (by decide) (by decide)).trans h.src
  have idx : y.regs[1] = bump i := l.idx.trans (ite_eq_right (by omega))
  have len : y.regs[2] = bump n := l.len
  have di : (d+bump i).toNat = d.toNat + i := by
    rw [show bump i = BitVec.ofNat 64 i from rfl,addr_sum _ _ (by omega)]
  have write : Inside Workspace (d+bump i) 1 :=
    ⟨by rw [di]; omega,by rw [di]; omega,fun p lo hi' => .inl ⟨by rw [di] at lo; omega,by rw [di] at hi'; omega⟩⟩
  have rd : Inside Inputs (a+bump i) 1 := (inp (by omega)).sub i 1 hi
  have avoid (v : BitVec 8) : Avoids SysTransition.Driver.Protected (Write.store (d+bump i) v).journal :=
    pathStore (by rw [di]; omega) (by rw [di]; omega)
  obtain ⟨hd,ha,disj⟩ := h.buffers (by omega)
  have ord : PrepCopy.Ordered false d a n := by
    simp only [PrepCopy.Ordered,Bool.false_eq_true,ite_false]
    omega
  have st := l.mem.step hd ha ord hi (i := i) rfl
  apply AvoidCert.atPc pc
  mcpy_step (NetRun.Pid.stamp _ _ SlotModel.PrepCopy.Bus.ip206e70 rfl sameMx rfl) with [arg,idx]
  · exact rd
  mcpy_step (NetRun.Pid.stamp _ _ SlotModel.PrepCopy.Bus.ip206e74 rfl sameMx rfl) with [l.ptr,idx]
  · exact write
  · exact avoid _
  slot_avoid_step (NetRun.Pid.stamp _ _ SlotModel.PrepCopy.Bus.ip206e78 rfl sameMx rfl) with
    [idx,Direct.Form.inc_value,bump_next]
  slot_avoid_step (NetRun.Pid.stamp _ _ SlotModel.PrepCopy.Bus.ip206e7b rfl sameMx rfl) with [len,bump_next]
  refine AvoidCert.atPc (pc := 0x206e7e) ?ipj ?goj
  case ipj => first | rfl | (direct_normalize; rfl) | simp
  case goj =>
  refine AvoidCert.jcc (NetRun.Pid.stamp _ _ SlotModel.PrepCopy.Bus.ip206e7e rfl sameMx rfl)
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

theorem memcpyGetcwd {d a : Addr} {n : Nat} {x : View} (h : MCaller d a n x)
    (inp : n ≠ 0 → Inside Inputs a n)
    (dlo : 0x629300 ≤ d.toNat) (dhi : d.toNat + n ≤ 0x629400) :
    SysTransition.Driver.Checked.Safe.Proof (PrepCopy.Bus.cost n) x
      (PrepCopy.Bus.Post 0x123fea0 0x204f4b d a n x) := by
  have bound : n < 2^64 := by omega
  refine (Checked.memcpyEntry h bound).bind fun _ start => ?_
  refine (AvoidCert.iterate (I := fun t y => MLoop x d a n t y) (limit := n) (cost := 5)
    (fun hi l => Checked.memcpyCycle h inp dlo dhi hi l) n (by omega) start).bind fun _ done => ?_
  exact Checked.memcpyRestore h done

theorem copyBounds {c : BitVec 32} {pos : Addr} {L : Nat} {w u : View}
    (_ : AtMemcpy c pos L w u) (_ : c.toNat < 256) (fit : L + 1 ≤ pos.toNat)
    (lpos : pos.toNat ≤ 0xff) (ls : L ≤ 60) :
    0x629300 ≤ ((pos - bump L) + 0x629300 : Addr).toNat ∧
    ((pos - bump L) + 0x629300 : Addr).toNat + L ≤ 0x629400 := by
  rw [dstNat pos L fit lpos ls]
  omega

theorem copyLow {c : BitVec 32} {pos : Addr} {L : Nat} {w u : View}
    (a : AtMemcpy c pos L w u) (small : c.toNat < 256) (fit : L + 1 ≤ pos.toNat)
    (lpos : pos.toNat ≤ 0xff) (ls : L ≤ 60) :
    0x629300 ≤ ((pos - bump L) + 0x629300 : Addr).toNat :=
  (copyBounds a small fit lpos ls).1

theorem copyHigh {c : BitVec 32} {pos : Addr} {L : Nat} {w u : View}
    (a : AtMemcpy c pos L w u) (small : c.toNat < 256) (fit : L + 1 ≤ pos.toNat)
    (lpos : pos.toNat ≤ 0xff) (ls : L ≤ 60) :
    ((pos - bump L) + 0x629300 : Addr).toNat + L ≤ 0x629400 :=
  (copyBounds a small fit lpos ls).2

open Lean Elab Command

elab "getcwd_level " id:ident : command => do
  let env ← getEnv
  let src := `Kernel.Proofs.Direct.SlotModel.ProcessRun
  let dst := `Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  let some (.thmInfo d) := env.find? (src ++ id.getId) | throwError "Expected a getcwd theorem"
  let replay := ProcessRun.DriverReplay.replayIn env src dst
  let type := replay d.type
  let value := (replay d.value).replace fun t =>
    if t.isAppOfArity ``ProcessRun.storeSlash 11 then
      let args := t.getAppArgs
      let h := args[8]!
      if h.isAppOf ``ProcessRun.AfterCopy.base then
        some (mkAppN t.getAppFn (args.set! 10 (mkAppN (mkConst ``slash) h.getAppArgs)))
      else none
    else if t.isAppOfArity ``Checked.memcpyGetcwd 8 then
      let args := t.getAppArgs
      let caller := args[4]!
      if caller.isAppOf ``ProcessRun.levelCaller then
        let lo := mkAppN (mkConst ``copyLow) caller.getAppArgs
        let hi := mkAppN (mkConst ``copyHigh) caller.getAppArgs
        some (mkAppN t.getAppFn ((args.set! 6 lo).set! 7 hi))
      else none
    else none
  liftCoreM (addDecl (.thmDecl { name := dst ++ id.getId, type, value, levelParams := d.levelParams }))

getcwd_level levelRoot
getcwd_level levelDeep
getcwd_level levelNextMem
getcwd_level doneToAfterK
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked headToDoneK
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked levelStepXK
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked loopRunK

end Checked

namespace Framed

theorem pathStore {a : Addr} {v : BitVec 8}
    (lo : 0x629300 ≤ a.toNat) (hi : a.toNat < 0x629400) :
    Avoids SysTransition.Driver.Framed.Protected (Write.store a v).journal :=
  SysTransition.Driver.Framed.protect (Checked.pathStore lo hi) (by omega) (.inl (by omega))

slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed Safe.routeGetcwd
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed Safe.tail2084f8
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed routedGetcwd
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed getcwdDenied
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed getcwdNoEnt
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed getcwdFrame
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed getcwdRootCall
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed getcwdUnwind
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed getcwdRootBad
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed getcwdRootEinval
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed getcwdCopiedTail
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed getcwdCopiedReturn
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed tailCall
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed tailEinval
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed subdirSetup
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed memcpyEntry
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed memcpyRestore
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed levelStart
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed levelFit
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed levelNoFit
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed start
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed Loop.step
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed Loop.found
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed Loop.last
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed strnlen_short
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed strnlen_full
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed strnlen_cost
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed slash
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed memcpyCycle
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed memcpyGetcwd
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed levelRoot
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed levelDeep
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed levelNextMem
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed doneToAfterK
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed headToDoneK
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed levelStepXK
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Checked
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed loopRunK

end Framed
end Kernel.Proofs.Direct.SlotModel.VisitGetcwd
