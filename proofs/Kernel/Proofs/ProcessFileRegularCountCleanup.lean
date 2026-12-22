import Kernel.Proofs.ProcessFileRegularCountRelease
import Kernel.Proofs.ProcessFileBlocksKill
import Kernel.Proofs.PrepMsrKillFamily

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (openFile)
open ProcessView.Files (Description Inode)
open Direct.ProcessRun (field_nat)
open SlotModel.FaultDispatch (Cleaned ExitStack)
open SlotModel.ProcessRun (cwd)
open SlotModel.ProcessRun.Orphan (state free free_state detach_identity free_identity write_identity
  cursor identity_state finish result result_fixed fixed)
open SlotModel.FsRecovery.Close (ObjectArea same_file)
open ProcessFilePool.Accounting (Same)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

theorem runActive {b : PlatformState} {i : Fin 16}
    (run : ProcessRun.field b i ProcessRun.lm.procStateOff = 1) :
    active b.cpu.external i :=
  .inl ((ProcessRun.field_load b i (off := 688) (by decide)).trans
    (congrArg UInt32.toBitVec run))

theorem keptActive {m n : Ram} {i : Fin 16}
    (fr : Frame ProcessRun.RoleBytes m n) : active n i ↔ active m i := by
  have eq : SlotModel.Schedule.stateWord n i = SlotModel.Schedule.stateWord m i :=
    (SlotModel.Kill.role_words fr i).1
  unfold active
  rw [eq]

theorem victimActive [Kernel.Proofs.NetworkConfig] {w e sig k b p i j c}
    (out : SlotModel.Kill.InactiveExit w e sig k b p i j c) : active b.cpu.external i :=
  (keptActive (i := i) out.roles).mp out.victim.live

theorem scanActive {i v : Fin 16} (m : Ram) (left : Nat) :
    active (SlotModel.ProcessRun.Orphan.scan i left m) v ↔ active m v := by
  induction left generalizing m with
  | zero => exact Iff.rfl
  | succ left ih =>
    rw [SlotModel.ProcessRun.Orphan.scan,ih]
    let t := cursor left
    change active (SlotModel.ProcessRun.Orphan.visit m i t) v ↔ active m v
    unfold SlotModel.ProcessRun.Orphan.visit
    split
    · exact Iff.rfl
    split
    · split
      next dead =>
        by_cases same : t = v
        · subst v
          change (state (free _ t) t = 1 ∨ state (free _ t) t = 2) ↔
            state m t = 1 ∨ state m t = 2
          rw [free_state,dead]
          decide
        have eq := identity_state ((detach_identity m v t).trans (free_identity _ same))
        change SlotModel.Schedule.stateWord _ v = SlotModel.Schedule.stateWord m v at eq
        unfold active
        rw [eq]
      have eq := identity_state (detach_identity m v t)
      change SlotModel.Schedule.stateWord _ v = SlotModel.Schedule.stateWord m v at eq
      unfold active
      rw [eq]
    exact Iff.rfl

theorem peerActive {i v : Fin 16} (m : Ram) (code : BitVec 32) (ne : i ≠ v) :
    active (result m i code) v ↔ active m v := by
  refine Iff.trans ?_ (scanActive (i := i) (v := v) m 16)
  have eq : state (result m i code) v = state (SlotModel.ProcessRun.Orphan.scan i 16 m) v := by
    dsimp only [result,finish]
    apply identity_state
    refine (write_identity (off := 720) _ v i code (by decide) (.inl ne)).trans ?_
    split
    · exact free_identity _ ne
    exact write_identity _ _ _ _ (by decide) (.inl ne)
  change SlotModel.Schedule.stateWord _ v = SlotModel.Schedule.stateWord _ v at eq
  unfold active
  rw [eq]

theorem sameHolders {m n : Ram} (files : Frame ObjectArea m n)
    (cwds : ∀ v, cwd n v = cwd m v)
    (status : ∀ v, cwd m v ≠ 0 → (active n v ↔ active m v))
    (u : Inode) (hi : 4 ≤ u.val) : count n u = count m u := by
  have rows := sameDescriptions (m := m) (r := n) (fun k => by
    rw [same_file files k]
    exact ⟨Iff.rfl,rfl,rfl⟩) u
  have dirs : dir n u = dir m u := by
    funext v
    unfold dir
    rw [cwds v]
    by_cases empty : cwd m v = 0
    · have absent : (cwd m v).toNat ≠ u.val := by
        rw [empty]
        change 0 ≠ u.val
        omega
      simp only [absent,and_false,↓reduceIte]
    have eq := status v empty
    unfold active at eq
    simp only [eq]
  unfold count
  rw [rows,dirs]

theorem orphanAccount {m : Ram} {i : Fin 16} (old : account m) (zero : cwd m i = 0)
    (code : BitVec 32) : account (result m i code) := by
  have fr := result_fixed m i code
  have high : Frame (fun p => 0x211d60 ≤ p.toNat) m (result m i code) := by
    apply fr.mono
    intro p hp
    unfold fixed Window
    exact ⟨fun v => by omega,by omega⟩
  have files : Frame ObjectArea m (result m i code) := high.mono fun _ h => h.1
  have dirs (v : Fin 16) : cwd (result m i code) v = cwd m v := by
    unfold cwd
    apply fr.load
    unfold Inside
    rw [field_nat v (by decide)]
    refine ⟨by omega,by omega,?_⟩
    intro p lo hi
    unfold fixed Window
    constructor
    · intro u
      by_cases a : u.val ≤ v.val <;> omega
    by_cases a : i.val ≤ v.val <;> omega
  have status (v : Fin 16) (held : cwd m v ≠ 0) :
      active (result m i code) v ↔ active m v :=
    peerActive m code (fun eq => held (eq ▸ zero))
  have fields (j : Nat) (hj : j < 256) : Same m (result m i code) j := by
    have := inodeAddr_bounds hj
    apply Same.slot hj
    apply high.mono
    intro p hp
    unfold Window at hp
    omega
  refine ⟨fun z => old.1 ((fields 0 (by decide)).2.symm.trans z),?_⟩
  intro u hi
  rw [sameHolders files dirs status u hi,(fields _ u.isLt).1,(fields _ u.isLt).2]
  exact old.2 u hi

theorem afterCleanup [Kernel.Proofs.NetworkConfig] {w : InitialWorld} {e : PlatformEnv} {s i : Fin 16} {a ret : Addr}
    {x y z : PlatformState} {m : Ram} {code : BitVec 32} (ha : ExitStack a)
    (entry : SlotModel.ProcessRun.AtCleanup w e s i a ret x y)
    (clean : Cleaned w e s i a y z)
    (mem : Frame Inputs (result z.cpu.external i code) m)
    (live : active x.cpu.external i) (old : account x.cpu.external) : account m := by
  obtain ⟨u,rel,mt⟩ := entry.release
  have updated := exitAccount (x := view x) old live ha rel
  have fr : Frame support u.ram z.cpu.external := by
    have input : ∀ p, support p → Inputs p := by
      intro p hp
      have := inside hp
      exact FsRun.Records.input ⟨by omega,by omega⟩
    refine (mt.mem.mono input).trans (clean.effect.frame.mono ?_)
    intro p hp
    have := ha.lo
    have := ha.bottom
    have := UserMap.count_nat i
    have := (SlotInit.bounds i 3 (by decide)).1
    have := inside hp
    refine ⟨input _ hp,?_⟩
    unfold UserMap.leaves Window
    rcases hp with (ino | ⟨k,row⟩ | ⟨v,cwd⟩) | ⟨v,state⟩
    · omega
    · unfold Window at row
      omega
    · unfold Window at cwd
      by_cases h : v.val ≤ i.val <;> omega
    · unfold Window at state
      by_cases h : v.val ≤ i.val <;> omega
  have dropped : cwd z.cpu.external i = 0 := by
    obtain ⟨r,_,small,done⟩ := rel.trace
    have equal : cwd z.cpu.external i = cwd u.ram i := by
      unfold cwd
      apply fr.load
      unfold Inside
      rw [field_nat i (by decide)]
      exact ⟨by omega,by omega,fun _ l h => .inl (.inr (.inr ⟨i,l,h⟩))⟩
    rw [equal,(ProcessFilePool.Accounting.directoryFields ha small done).2 i,ite_eq_left rfl]
  exact framed (mem.mono fun _ hp => hp.input)
    (orphanAccount (stable fr updated) dropped code)

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
