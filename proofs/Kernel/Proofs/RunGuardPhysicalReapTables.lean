import Kernel.Proofs.AssemblyDormantFds
import Kernel.Proofs.ProcessRunExitFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Guarantees.Transport (fdAddr)
open NetRun.DenialVisit (DormantFds)
open SlotModel.ProcessRun (fdBytes same_entry Released releaseFixed exit_room drop_frame
  outsideDrop OrphanEntry)
open SlotModel.FaultDispatch (ExitStack Cleaned OffExit)
open SlotModel.FsRecovery.Close (Room OutsideTable)
open SlotModel.ProcessRun.Orphan (fixed state result result_fixed result_peer identity_state final_roles)
open SlotModel.Kill (stateWord role_words)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 390000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {i v : Fin 16} {d : Fin 32}
  {a ret p : Addr} {x y : View} {b c : PlatformState} {m n r : Ram} {code : BitVec 32}

structure ReapTables (i : Fin 16) (m n : Ram) : Prop where
  filter : Frame (Window 0x62a9c0 22) m n
  closed : ∀ d, (ramReadU16 n (fdAddr FsRun.lm i d)).toNat = 0
  other : ∀ t, t ≠ i → Frame (fdBytes t) m n

omit [Kernel.Proofs.NetworkConfig] in
theorem ReapTables.fdInput (h : fdBytes v p) : Inputs p := by
  unfold fdBytes Window at h
  exact SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)

omit [Kernel.Proofs.NetworkConfig] in
theorem ReapTables.filterInput (h : Window 0x62a9c0 22 p) : Inputs p := by
  unfold Window at h
  exact SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)

omit [Kernel.Proofs.NetworkConfig] in
theorem ReapTables.number (f : Frame (fdBytes v) m n) (d : Fin 32) :
    (ramReadU16 n (fdAddr FsRun.lm v d)).toNat = (ramReadU16 m (fdAddr FsRun.lm v d)).toNat := by
  rw [← FsRecovery.entry_number,same_entry f d,FsRecovery.entry_number]

omit [Kernel.Proofs.NetworkConfig] in
theorem ReapTables.keep (t : ReapTables i m n) (filter : Frame (Window 0x62a9c0 22) n r)
    (fds : ∀ v, Frame (fdBytes v) n r) : ReapTables i m r :=
  ⟨t.filter.trans filter,fun d => (number (fds i) d).trans (t.closed d),
    fun v ne => (t.other v ne).trans (fds v)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ReapTables.released (ha : ExitStack a) (h : Released x i a ret y) :
    ReapTables i x.ram y.ram := by
  have := ha.lo
  have := ha.word
  refine ⟨(h.frame ha).mono ?_,?_,fun v ne => (h.frame ha).mono ?_⟩
  · intro q hp
    unfold Window at hp
    unfold releaseFixed OutsideTable Window
    exact ⟨by omega,by omega,by omega,by omega⟩
  · obtain ⟨z,files,small,dir⟩ := h.trace
    have st := Room.next (n := 72) (exit_room ha)
    have := (st.inode (by decide)).prev
    have f : Frame (fdBytes i) z.ram y.ram := by
      refine Frame.trans ((drop_frame (exit_room ha) small).mono ?_)
        ((dir.effect.frame small (st.inode (by decide))).mono ?_)
      · intro q hq
        unfold fdBytes Window at hq
        unfold outsideDrop Window
        exact ⟨by omega,by omega,by omega⟩
      intro q hq
      unfold fdBytes Window at hq
      exact ⟨.inl (by omega),.inl (by omega)⟩
    exact fun d => (number f d).trans (files.effect.all st d).1
  intro q hp
  unfold fdBytes Window at hp
  unfold releaseFixed OutsideTable Window
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem ReapTables.cleaned {s : Fin 16} (ha : ExitStack a)
    (h : Cleaned w e s i a b c) (t : ReapTables i m b.cpu.external) :
    ReapTables i m c.cpu.external := by
  apply t.keep
  · apply h.effect.frame.mono
    intro q hp
    have := ha.lo
    have := ha.bottom
    have := UserMap.count_nat i
    have := (SlotInit.bounds i 3 (by decide)).1
    refine ⟨filterInput hp,?_⟩
    unfold Window at hp
    unfold UserMap.leaves Window
    omega
  intro v
  apply (h.table ha).mono
  intro q hp
  have := UserMap.count_nat i
  unfold fdBytes Window at hp
  unfold Window
  exact ⟨by omega,by omega⟩

theorem ReapTables.orphan (ha : ExitStack a) (h : OrphanEntry w e i a ret b c) :
    ReapTables i b.cpu.external c.cpu.external := by
  obtain ⟨_,entry,clean⟩ := h.cleanup
  obtain ⟨_,rel,mt⟩ := entry.release
  exact cleaned ha clean ((released ha rel).keep (mt.mem.mono fun _ hp => filterInput hp)
    (fun _ => mt.mem.mono fun _ hp => fdInput hp))

omit [Kernel.Proofs.NetworkConfig] in
theorem ReapTables.finished (t : ReapTables i m n)
    (roles : Frame ProcessRun.RoleBytes m n) (mem : Frame Inputs (result n i code) r) :
    Frame (Window 0x62a9c0 22) m r ∧ (DormantFds m → DormantFds r) := by
  have fix := (result_fixed n i code)
  have fds (u : Fin 16) : Frame (fdBytes u) n r := by
    refine Frame.trans (fix.mono ?_) (mem.mono fun _ hp => fdInput hp)
    intro q hp
    unfold fdBytes Window at hp
    unfold fixed Window
    exact ⟨fun _ => by omega,by omega⟩
  constructor
  · refine t.filter.trans (Frame.trans (fix.mono ?_) (mem.mono fun _ hp => filterInput hp))
    intro q hp
    unfold Window at hp
    unfold fixed Window
    exact ⟨fun _ => by omega,by omega⟩
  intro old u dead d
  rw [number (fds u) d]
  by_cases same : u = i
  · subst u
    exact t.closed d
  rw [number (t.other u same) d]
  apply old u
  rw [← (role_words roles u).1]
  by_cases zombie : state n u = 3
  · exact .inr zombie
  have eq : stateWord r u = stateWord n u :=
    (role_words (final_roles mem) u).1.trans (identity_state (result_peer code (Ne.symm same) zombie))
  rw [eq] at dead
  exact dead

end Kernel.Proofs.Direct.RunGuardCold
