import Kernel.Proofs.NicBarEarlyLive
import Kernel.Proofs.ColdGuardPagingNicBarPC
import Kernel.Proofs.ColdGuardPagingNicFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early.Bar
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Registry
open Kernel.Proofs.Direct.NicBar
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192

omit [Kernel.Proofs.NetworkConfig] in
theorem preceding :
    ∀ k : Fin 10, pinnedByte (0x6b85+k.val) ≠ 0xc7 ∧ pinnedByte (0x6b85+k.val) ≠ 0x89 := by
  decide +kernel

omit [Kernel.Proofs.NetworkConfig] in
theorem opcode {pc : Addr} {ext : Bool} {am : AddrMode} {src : Source}
    (bytes : Encoded pc (encoding ext am src)) :
    let off := pc.toNat - 0x1ff000 + (prefixes ext).length
    pinnedByte off = 0xc7 ∨ pinnedByte off = 0x89 := by
  have lt : (prefixes ext).length < (List.range (encoding ext am src).length).length := by
    cases ext <;> cases src <;> simp [prefixes,encoding]
  have atOp := congrArg (fun bs : List UInt8 => bs[(prefixes ext).length]?) bytes.2.2
  rw [List.getElem?_map,List.getElem?_eq_getElem lt,List.getElem_range,Option.map_some] at atOp
  have tag : (encoding ext am src)[(prefixes ext).length]? = some 0xc7 ∨
      (encoding ext am src)[(prefixes ext).length]? = some 0x89 := by
    cases ext <;> cases src <;> simp [prefixes,encoding]
  exact tag.imp (fun h => Option.some.inj (atOp.trans h)) (fun h => Option.some.inj (atOp.trans h))

omit [Kernel.Proofs.NetworkConfig] in
theorem nextNotRx {pc next base : Addr} {reg : BitVec 5} {off : Nat} {src : Source}
    (site : NicBar.At pc next reg base off src) : next ≠ FsRun.lm.rxCopyEntryPc := by
  rintro rfl
  obtain ⟨ext,am,store,advance,_⟩ := site
  have bounds : (prefixes ext).length + 2 ≤ (encoding ext am src).length ∧
      (encoding ext am src).length ≤ (prefixes ext).length + 11 := by
    have := am.tail_length_le
    cases src <;> simp only [encoding,List.length_append,List.length_cons,immBytes_length] <;> omega
  have low := store.bytes.1.1
  have high := store.bytes.2.1
  have finish : pc.toNat + (encoding ext am src).length = 0x205b90 := by
    change pc + BitVec.ofNat 64 (encoding ext am src).length = 0x205b90 at advance
    have e := congrArg BitVec.toNat advance
    have small : (encoding ext am src).length < 2^64 := by omega
    have total : pc.toNat + (encoding ext am src).length < 2^64 := by omega
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,
      Nat.mod_eq_of_lt total] at e
    exact e
  let offset := pc.toNat - 0x1ff000 + (prefixes ext).length
  let k : Fin 10 := ⟨offset - 0x6b85,by unfold offset; omega⟩
  have addr : 0x6b85 + k.val = offset := by unfold k offset; dsimp only; omega
  have no := preceding k
  rw [addr] at no
  exact (opcode store.bytes).elim no.1 no.2

omit [Kernel.Proofs.NetworkConfig] in
theorem firstNotRx {pc next base : Addr} {reg : BitVec 5} {off : Nat} {src : Source}
    (site : NicBar.At pc next reg base off src) : pc ≠ FsRun.lm.rxCopyEntryPc := by
  rintro rfl
  obtain ⟨ext,am,store,_⟩ := site
  have head := congrArg (fun bs : List UInt8 => bs[0]?) store.bytes.2.2
  have pos : 0 < (List.range (encoding ext am src).length).length := by
    cases ext <;> cases src <;> simp [prefixes,encoding]
  rw [List.getElem?_map,List.getElem?_eq_getElem pos,List.getElem_range,Option.map_some] at head
  have mismatch : (encoding ext am src)[0]? ≠ some 0x55 := by
    cases ext <;> cases src <;> simp [prefixes,encoding]
  exact mismatch (head.symm.trans (by decide +kernel))

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i j n : Nat} {o : StepObs} {R : Resume.Post}

def StoreCursor (e : PlatformEnv) (sig : SignalSchedule) (i : Nat) (b : PlatformState) : Prop :=
  b.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc ∧ (b.cpu.Event_Blocked.NMI_BLOCKED = true →
    ∀ {d u}, Edge e sig i b d u → d.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc)

omit [Kernel.Proofs.NetworkConfig] in
theorem unblocked (free : b.cpu.Event_Blocked.NMI_BLOCKED = false)
    (no : b.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc) : StoreCursor e sig i b :=
  ⟨no,fun yes => Bool.noConfusion (free.symm.trans yes)⟩

theorem advanceStore (pre : StoreCursor e sig i b) (edge : Edge e sig i b c o)
    (h : NicBar.Checked w e sig i b c o) : StoreCursor e sig (i+1) c := by
  rcases h with irq | ⟨_,_,_,ret⟩
  · cases irq with
    | enter _ trip =>
      refine ⟨?_,?_⟩
      · rw [trip.trip.delivery.rip]
        decide
      · intro _ d u step
        have same := (PlatformStepResult.next.inj (trip.trip.leave.symm.trans step)).1
        rw [← same]
        exact fun eq => pre.1 (trip.trip.restore.resumes.2.1.symm.trans eq)
    | leave trip => exact unblocked trip.boundary.free (pre.2 trip.trip.block.2 edge)
  · obtain ⟨_,_,_,site,_,_⟩ := ret.site
    have before := ret.before
    obtain ⟨t,issue,rfl,rfl⟩ := ret.bus
    exact unblocked (issue.ready (before.raise _)).cpu.free
      (fun eq => nextNotRx site (issue.raw.pc.symm.trans eq))

theorem checked (hw : valid w) (pre : StoreCursor e sig i b)
    (h : PC.protect (NicBar.Checked w e sig) i b c o) : Kept (NicBar.Checked w e sig) i b c o :=
  ⟨h,pre.1,h.1.registryFrame.mono fun _ hp => BudgetBytes.nic hp hw⟩

theorem detourStore (hw : valid w) (pre : StoreCursor e sig i b)
    (path : Resume.Detour e sig (PC.protect (NicBar.Checked w e sig)) i b j c) :
    Resume.Detour e sig (Kept (NicBar.Checked w e sig)) i b j c ∧ StoreCursor e sig j c := by
  cases path with
  | one edge chk => exact ⟨.one edge (checked hw pre chk),advanceStore pre edge chk.1⟩
  | two edge chk ret last =>
    have mid := advanceStore pre edge chk.1
    exact ⟨.two edge (checked hw pre chk) ret (checked hw mid last),advanceStore mid ret last.1⟩

theorem followStores (hw : valid w) (path : Resume.PlanCost e sig (PC.protect (NicBar.Checked w e sig)) n i b R)
    (start : StoreCursor e sig i b) :
    Resume.PlanCost e sig (Kept (NicBar.Checked w e sig)) n i b
      (fun j c => R j c ∧ StoreCursor e sig j c) := by
  revert start
  induction path with
  | here result => exact fun h => .here ⟨result,h⟩
  | @segment A G Inv Next Done a i b R init normal pause rank down zero post =>
    intro pre
    let both : Resume.Assertion A := fun x k y => Inv x k y ∧ StoreCursor e sig k y
    refine .segment (G := G) (Inv := both) (Next := Next) (Done := Done)
      ⟨init,pre⟩ ?_ ?_ rank down zero ?_
    · rintro x k y ⟨h,cur⟩ more block
      obtain ⟨z,d,o,mv,edge,chk,fwd,carry⟩ := normal h more block
      exact ⟨z,d,o,mv,edge,checked hw cur chk,⟨fwd,advanceStore cur edge chk.1⟩,carry⟩
    · rintro x k y ⟨h,cur⟩ more go
      obtain ⟨l,d,det,fwd,spent⟩ := pause h more go
      obtain ⟨checked,next⟩ := detourStore hw cur det
      exact ⟨l,d,checked,⟨fwd,next⟩,spent⟩
    · exact fun done h => ⟨post done h.1,h.2⟩
  | bind _ _ ih next =>
    intro pre
    exact (ih pre).bind fun h => next h.1 h.2

theorem protectCost (path : Resume.PlanCost e sig (NicBar.Checked w e sig) n i b R)
    (hw : valid w) (free : b.cpu.Event_Blocked.NMI_BLOCKED = false)
    (skip : PC.skip b) (no : b.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc) :
    Resume.PlanCost e sig (Kept (NicBar.Checked w e sig)) n i b R :=
  (followStores hw (NicBar.protectCost path free skip) (unblocked free no)).weaken fun h => h.1

end Kernel.Proofs.Direct.NetRun.Early.Bar
