import Kernel.Proofs.DwordCompareWritePhysical
import Kernel.Proofs.FsRunPipeUpdate

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.FsRun (Records RuntimeTables SameChannels)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j : Fin 16}
  {s ret v p : Addr} {x y z : View} {b c : PlatformState} {m r : Ram} {t : Nat}
  {J : Addr → UInt8 → Prop}

def callerByte (s p : Addr) :=
  (0x20d000 ≤ p.toNat ∧ p.toNat < 0x211d60) ∨
  (s.toNat+104 ≤ p.toNat ∧ p.toNat < 0x1240000) ∨
  BootPT.area p ∨ (47 * 2^30 ≤ p.toNat ∧ p.toNat < 2^38)

omit [Kernel.Proofs.NetworkConfig] in
theorem callerByte.visibleAt (w : InitialWorld) (h : callerByte s p) (area : CopyArea s) :
    visible w p := by
  rcases h with low|stack|tables|slot
  · exact recorded w ⟨low.1,by omega⟩
  · have := area.lo
    exact .inl (Direct.HighCert.Support.inputs _ (Workspace.input (.inr (.inl (by omega)))))
  · exact .inl (Direct.HighCert.Support.inputs _ (Direct.Inputs.tables tables))
  exact .inl (.inr (by omega))

omit [Kernel.Proofs.NetworkConfig] in
theorem callerByte.free (h : callerByte s p) (area : CopyArea s) (x : View) :
    undisturbed x s p := by
  have := area.lo
  have := area.hi
  have := area.lower
  have := countBound x.regs[1]
  have base : kbuf.toNat = 0x629980 := rfl
  unfold callerByte BootPT.area at h
  unfold undisturbed buffered spill Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Source.context (src : Source w i s ret x) : Context w i x.ram :=
  ⟨src.data,src.tree,src.backing,src.present,src.tables,src.layout,src.pool⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Context.after (h : Context w i m) (fr : Frame (callerByte s) m r)
    (keep : Direct.HighCert.Backing m r) (tables : RuntimeTables w r) : Context w i r := by
  refine ⟨h.data.frame (fr.mono ?_),h.tree.frame (fr.mono ?_),fun a ha => keep a (h.backing a ha),
    fun a ha => keep a (h.present a ha),tables,h.layout.frame (fr.mono ?_),h.pool.keep keep⟩
  · intro a ha
    unfold Direct.UserMap.layoutArea Window at ha
    exact .inl (by omega)
  · exact fun a ha => .inr (.inr (.inl (UserState.pages_area i a ha)))
  intro a ha
  unfold Window at ha
  exact .inl (by omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem sameRecords (inv : RuntimeTables w m) (fr : Frame Records m r) :
    RuntimeTables w r ∧ SameChannels m r :=
  ⟨inv.frame fr,Direct.FsRun.TableBytes.channels (fr.mono fun _ => Direct.FsRun.TableBytes.records)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem LowOutcome.tables (h : LowOutcome w x i s ret z) (area : CopyArea s)
    (inv : RuntimeTables w x.ram) : RuntimeTables w z.ram ∧ SameChannels x.ram z.ram := by
  cases h with
  | stop _ _ _ fr =>
    apply sameRecords inv
    apply fr.mono
    intro a ha
    have := area.lo
    have := area.top
    exact ⟨recorded w ha,by unfold Records at ha; unfold Window; omega⟩
  | fail _ _ fr =>
    exact sameRecords inv (fr.mono fun _ ha => ⟨recorded w ha,(area.meta x ha.2).1⟩)
  | pipe p _ _ _ _ _ q =>
    exact inv.write_pipe p (q.records area) q.out.present q.bound

omit [Kernel.Proofs.NetworkConfig] in
theorem LowOutcome.caller (h : LowOutcome w x i s ret z) (area : CopyArea s) :
    Frame (callerByte s) x.ram z.ram :=
  (h.frame area).mono fun _ ha => ⟨ha.visibleAt w area,ha.free area x⟩

structure Completed (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (s ret : Addr)
    (b c : PlatformState) : Prop where
  ready : HighCert.Ready w e c
  kernel : KernelState c
  kept : Kept b c
  data : DataKept b c
  abi : ∃ v, ABI (view b) (s+80) ret v (view c)
  afterCall : Context w i c.cpu.external
  channels : SameChannels b.cpu.external c.cpu.external
  caller : Frame (callerByte s) b.cpu.external c.cpu.external

theorem Arrived.completed (a : Arrived w e b (LowReturn (view b) i s ret) c)
    (src : Source w i s ret (view b)) : Completed w e i s ret b c := by
  have post := a.lowOutcome
  have fr := post.caller src.area
  obtain ⟨tables,same⟩ := post.tables src.area src.tables
  exact ⟨a.result.1,a.result.2.1,a.result.2.2.1,a.result.2.2.2.1,post.abi,
    src.context.after fr a.keep tables,same,fr⟩

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
