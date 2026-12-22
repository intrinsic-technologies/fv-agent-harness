import Kernel.Proofs.UserRunFrame
import Kernel.Proofs.UserInstr
import Kernel.Proofs.ServiceTailRearm

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution RunSecurity
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {k : Nat} {b c d : PlatformState} {i : Fin 16} {t : BusCpu}

omit [Kernel.Proofs.NetworkConfig] in
theorem mmio_empty (hw : valid w) (empty : Kernel.Proofs.Checked.Ena.barEvents c.nic.cfg c.cpu.external = [])
    (wr : Writes w awsInterruptProfile sig k c i t) :
    (complete e (raiseSignal (sig k) c) t).2.mmioWrites = [] := by
  change Kernel.Proofs.Checked.Ena.barEvents (raiseSignal (sig k) c).nic.cfg t.external.ram = []
  rw [(raised_fields (sig k) c).1]
  exact Service.Shadow.events_frame empty
    ((Service.bar_support hw c.nic.cfg wr.nic).mono fun _ h => h.1)

def StoreBound (i : Fin 16) (e : PlatformEnv) (a : PlatformState) : Prop :=
  ∀ p v, (p,v) ∈ storesAt e a → (c6iMetalLayout.slotRange i).contains p ∨
    TrapFrameBytes c6iMetalLayout p ∨ NmiFrameBytes awsInterruptProfile p

omit [Kernel.Proofs.NetworkConfig] in
theorem bound_of_step (step : BusStep e b t)
    (bound : ∀ p v, (p,v) ∈ t.external.storesRev →
      (c6iMetalLayout.slotRange i).contains p ∨ TrapFrameBytes c6iMetalLayout p ∨
        NmiFrameBytes awsInterruptProfile p) :
    StoreBound i e b := by
  intro p v hit
  rw [step.stores,List.mem_reverse] at hit
  exact bound p v hit

omit [Kernel.Proofs.NetworkConfig] in
theorem post_bound (step : BusStep e b t) (post : UserInstr.Post i b.cpu t) :
    StoreBound i e b := by
  apply bound_of_step step
  intro p v hit
  rcases post.stores (p,v) hit with slot | ⟨_,trap⟩
  · exact .inl slot
  · exact .inr (.inl trap)

def StoreCases (i : Fin 16) (e : PlatformEnv) (a c : PlatformState) (t : BusCpu) : Prop :=
  ∀ p v, (p,v) ∈ storesAt e a → (c6iMetalLayout.slotRange i).contains p ∨
    (t.CPL = 0 ∧ (TrapFrameBytes c6iMetalLayout p ∨
      ((c.cpu.Event_Blocked.NMI_BLOCKED = false ∧ t.Event_Blocked.NMI_BLOCKED = true) ∧
        NmiFrameBytes awsInterruptProfile p)))

omit [Kernel.Proofs.NetworkConfig] in
theorem post_cases (step : BusStep e b t) (post : UserInstr.Post i b.cpu t) :
    StoreCases i e b c t := by
  intro p v hit
  rw [step.stores,List.mem_reverse] at hit
  rcases post.stores (p,v) hit with slot | ⟨cpl,trap⟩
  · exact .inl slot
  · exact .inr ⟨cpl,.inl trap⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem post_writes (hw : valid w) (post : UserInstr.Post i (raiseSignal (sig k) c).cpu t) :
    Writes w awsInterruptProfile sig k c i t := by
  apply ordinaryWrites hw post.system
  rcases post.control with user | ⟨kernel,gate⟩
  · refine .inl ⟨user,post.frame.mono ?_⟩
    intro p outside h
    rcases h with slot | ⟨zero,_⟩
    · exact outside slot
    · rw [user] at zero
      contradiction
  · exact .inr ⟨kernel,gate,post.frame.mono fun _ hp =>
      fun h => h.elim hp.1 fun h' => hp.2 h'.2⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem post_preserved (hw : valid w) (masked : c.cpu.RFLAGS.extractLsb' 9 1 = 0#1)
    (post : UserInstr.Post i (raiseSignal (sig k) c).cpu t) : Preserved w c t := by
  apply preserved hw (post_writes hw post)
  rw [post.masked,(raised_fields (sig k) c).2.2.2.2.2.2.2.2.2,masked]

omit [Kernel.Proofs.NetworkConfig] in
theorem StoreBound.excludes (h : StoreBound i e b) {p : Addr} {v : UInt8}
    (hit : (p,v) ∈ storesAt e b) (away : Away i p) : False := by
  rcases h p v hit with slot | trap | nmi
  · exact away.1 slot
  · exact away.2.1 trap
  · exact away.2.2 nmi

omit [Kernel.Proofs.NetworkConfig] in
theorem StoreBound.other (hw : valid w) (h : StoreBound i e b) {j : Fin 16}
    (ne : j ≠ i) : ∀ p v, (p,v) ∈ storesAt e b → ¬ (c6iMetalLayout.slotRange j).contains p :=
  fun _ _ hit slot => h.excludes hit (stable_away hw
    (.inr (.inr (.inr (.inr ⟨j,ne,slot⟩))))).1

theorem StoreBound.ioStores (hw : valid w) (h : StoreBound i e b) (s : TraceStates) (k : Nat) :
    Transport.ioStores KernelLinkMap.pinned pin s k (storesAt e b) := by
  intro p v hit
  have out : ¬ (0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) :=
    fun inside => h.excludes hit (nic_away hw (.inl inside))
  refine ⟨?_,?_,?_⟩
  · change 0x1604000 ≤ p.toNat → p.toNat < 0x1605000 → _
    intro lo hi
    exfalso
    omega
  · change 0x1620000 ≤ p.toNat → p.toNat < 0x1630000 → _
    intro lo hi
    exfalso
    omega
  · change 0x1606000 ≤ p.toNat → p.toNat < 0x1607000 → _
    intro lo hi
    exfalso
    omega

omit [Kernel.Proofs.NetworkConfig] in
private theorem fixed_range {a : Addr} {n j : Nat}
    (lo : 0x200000 ≤ a.toNat) (hi : a.toNat + n ≤ 0x1200000) (lt : j < n) :
    Stable i (a + BitVec.ofNat 64 j) := by
  left
  change 0x200000 ≤ (a + BitVec.ofNat 64 j).toNat ∧ (a + BitVec.ofNat 64 j).toNat < 0x1200000
  rw [addr_sum a j (by omega)]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem counters (f : Frame (Stable i) c.cpu.external d.cpu.external) :
    Tx.txFramesCounterVal KernelLinkMap.pinned d = Tx.txFramesCounterVal KernelLinkMap.pinned c ∧
    Tx.txBytesCounterVal KernelLinkMap.pinned d = Tx.txBytesCounterVal KernelLinkMap.pinned c :=
  ⟨congrArg BitVec.toNat (f.read_word8 0x62a988
      fun _ h => fixed_range (n := 8) (by decide) (by decide) h),
    congrArg BitVec.toNat (f.read_word8 0x62a990
      fun _ h => fixed_range (n := 8) (by decide) (by decide) h)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem stage {m n : Ram} (f : Frame (Stable i) m n) :
    ramReadBytes n bootScratch.base bootScratch.size =
      ramReadBytes m bootScratch.base bootScratch.size :=
  f.read_slice _ _ fun _ h => fixed_range (n := 4096) (by decide) (by decide) h

end Kernel.Proofs.Direct.UserRun
