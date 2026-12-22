import Kernel.Proofs.ProcessExecValidateDriver
import Kernel.Proofs.ProcessFilesBulk

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert.ExecValidation
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Direct.ProcessFiles
open Direct.ProcessFiles.Exec.Validation (Preserves)
open SlotModel.ProcessRun.ExecPre (PtrCall ptr_keep_low strbuf_bounds str_away)
open SlotModel.StackCopy (KStack PhysKeep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 640000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k n : Nat} {a c : PlatformState} {o : StepObs} {i : Fin 16}
  {K D : Addr → Prop} {C : Prop} {J : Addr → UInt8 → Prop}

def Wide (K : Addr → Prop) (p : Addr) : Prop := K p ∨ Direct.FsRun.Metadata p

def StoresOffPool (J : Addr → UInt8 → Prop) : Prop :=
  ∀ p v, J p v → ¬ c6iMetalLayout.ramfsPool.contains p

omit [Kernel.Proofs.NetworkConfig] in
theorem slotOffPool (i : Fin 16) : StoresOffPool (UserCopy.Bulk.slotStores true i) := by
  intro p v hit hp
  have lo := (c6iMetalLayout_slotBounds i).1
  have base := hit.2.1
  have hi : p.toNat < 47 * 2^30 := hp.2
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem wideStack (free : ∀ p, K p → ¬ KStack p) (p : Addr) (hp : Wide K p) : ¬ KStack p := by
  rcases hp with old | md
  · exact free p old
  unfold Direct.FsRun.Metadata Window at md
  unfold KStack
  omega

theorem widePause (pause : KernelPauseStep w e sig k a c o) (old : StoresAvoid K e sig k a) :
    StoresAvoid (Wide K) e sig k a := by
  rintro p v mem (h | md)
  · exact old p v mem h
  have irq := pause.high.stores p v mem
  rw [InterruptFrame.inside] at irq
  unfold Direct.FsRun.Metadata Window at md
  omega

abbrev Tracked (C : Prop) (K D : Addr → Prop) (J : Addr → UInt8 → Prop)
    (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  SysTransition.WithRx (NanoTime.Sys.WithControl (KernelCode.Checked D J w e sig
    (TameCheckS C K D J w e sig)))

theorem preserve (hw : valid w) (off : StoresOffPool J)
    (hit : Tracked C (Wide K) D J w e sig k a c o) :
    Preserves (Tracked C K D J w e sig) k a c o := by
  obtain ⟨⟨⟨step,⟨⟨priv,avoid⟩,skip,mx⟩,slot⟩,control⟩,rx⟩ := hit
  refine ⟨⟨⟨⟨step,⟨⟨priv,fun p v mem hp => avoid p v mem (.inl hp)⟩,skip,mx⟩,slot⟩,
    control⟩,rx⟩,?_,?_⟩
  · have kept : StoresAvoid Direct.FsRun.Metadata e sig k a :=
      fun p v mem hp => avoid p v mem (.inr hp)
    obtain ⟨_,ret,fr⟩ := RunService.cpu_frame step.replays kept
    refine fr.trans (device_frame_on step.edge ret step.trace.dma
      (SysTransition.trace_bar step.trace) ?_)
    intro p hp nic
    have := RunSecurity.nic_bound hw nic
    unfold Direct.FsRun.Metadata Window at hp
    omega
  · have kept : StoresAvoid c6iMetalLayout.ramfsPool.contains e sig k a := by
      intro p v mem hp
      have outside := poolOutside hw hp
      exact off p v (step.trace.journal mem outside.2 outside.1.1) hp
    obtain ⟨_,ret,fr⟩ := RunService.cpu_frame step.replays kept
    exact fr.trans (device_frame_on step.edge ret step.trace.dma
      (SysTransition.trace_bar step.trace) (Direct.HighCopy.PoolBacked.off_nic hw))

theorem pointer {va ret : Addr} {x : View} (hw : valid w) (h : PtrCall i va ret x)
    (slot : i ≠ 0) (handler : KernelHandler w e sig) (ready : Ready w e a)
    (state : KernelState a) (same : Direct.HighCert.Matches (fun _ => False) x (view a))
    (fr : Frame (Resume.StableByte w) x.ram a.cpu.external) :
    ∃ n, Ordinary.Cost e sig (Preserves (ExecPtrTickS True (fun _ => False) (fun _ _ => False) w e sig))
      n k a (fun _ => KernelResult (fun _ => False) w e a
        (Direct.UserCopy.Bulk.Result false i va 0x123fec0 8 0x123fe50 ret x)) := by
  obtain ⟨n,run⟩ := StackCopy.UserCopy.Bulk.fileIn (P := fun _ => True) hw x.ram i va 8
  have low := h.low'
  have e0 : (0x123fec0 : Addr).toNat = 0x123fec0 := by decide
  have dstu : Direct.UserCopy.Bulk.user (!false) x = 0x123fec0 := by
    simp [Direct.UserCopy.Bulk.user,h.dst]
  have stack := wideStack (K := PhysKeep) (fun _ hp hs => PhysKeep.stack_off hs hp)
  have cert := run (C := True) (K := Wide PhysKeep) (D := fun _ => False)
    (J := fun p _ => Workspace p ∨ False) (q := 0x123fec0) h.request
    (fun _ _ => by rw [dstu]; exact low.buffers (fun _ => False) false)
    (fun _ _ => low.journal (fun e => absurd e (by decide))) (fun _ => slot)
    (fun _ k hk hp => by
      have hk' : k < 8 := by simpa using hk
      have sum := addr_sum (0x123fec0 : Addr) k (by omega)
      have high := (UserState.slot_high (s := 0) hp).1
      unfold bump at high
      omega) stack
    (fun _ hp => by
      rcases hp with old | md
      · have := ptr_keep_low old
        omega
      unfold Direct.FsRun.Metadata Window at md
      omega)
    (fun k hk hp => by
      have hk' : k < 8 := by simpa using hk
      have := addr_sum (0x123fec0 : Addr) k (by omega)
      unfold bump at hp
      exact stack _ hp (by unfold KStack; omega))
    (fun _ _ => low.offKey hw) trivial
  have plan := FileTrack.follow (i := k) cert (UserCopy.Bulk.Low.protects hw (fun _ _ f => f.elim))
    handler ready state same fr Direct.HighCert.Policy.none trivial
    (fun q => widePause q (physKeep_pause q))
  have off : StoresOffPool (fun p _ => Workspace p ∨ False) :=
    fun _ _ hit hp => (poolOutside hw hp).2 (hit.resolve_right id)
  exact ⟨n,Ordinary.Cost.weaken (Ordinary.Cost.map plan
    (fun _ _ _ _ _ hit => preserve hw off hit)) fun out => out.2⟩

theorem copyString {x : View} {ret L : Addr} (handler : KernelHandler w e sig)
    (ready : Ready w e a) (seg : KernelState a)
    (same : Matches (fun _ => False) x (view a))
    (stable : Frame (Resume.StableByte w) x.ram a.cpu.external)
    (call : UserCopy.Str.Caller i 0x123fe60 ret x) (slot : i ≠ 0)
    (dst : x.regs[6] = L + 0x210b20) (room : x.regs[1] = 0x1000 - L) (len : L.toNat ≤ 0x1000) :
    ∃ n, Ordinary.Cost e sig (Preserves (FsRun.Resolve.CopyTickS w e sig)) n k a
      (fun _ => KernelResult (fun _ => False) w e a
        (Direct.UserCopy.Str.Post i 0x123fe60 ret x)) := by
  have free : ∀ l, l < x.regs[1].toNat → ¬ Wide PhysKeep (x.regs[6] + bump l) := by
    rintro l hl (old | md)
    · exact str_away dst room len l hl old
    obtain ⟨e1,e2⟩ := strbuf_bounds len
    rw [room,e2] at hl
    rw [dst] at md
    have : (L + 0x210b20 + bump l).toNat = (L + 0x210b20).toNat + l :=
      addr_sum _ l (by omega)
    unfold Direct.FsRun.Metadata Window at md
    omega
  obtain ⟨n,_,cert⟩ := StackCopy.UserCopy.Str.copyFile (P := fun _ => True)
    (w := w) (C := True) (K := Wide PhysKeep) (D := fun _ => False) (J := fun _ _ => False)
    call (fun _ => slot) (wideStack (fun _ hp hs => PhysKeep.stack_off hs hp)) free
  have plan := FileTrack.follow (i := k) cert (fun _ _ h => h.elim) handler ready seg
    same stable Direct.HighCert.Policy.none trivial (fun q => widePause q (FsRun.Resolve.physPause q))
  refine ⟨n,Ordinary.Cost.weaken (Ordinary.Cost.map plan ?_) fun out => out.2⟩
  intro t b d o edge hit
  obtain ⟨orig,frames⟩ := preserve (J := fun _ _ => False) ready.world (fun _ _ h => h.elim) hit
  exact ⟨⟨⟨⟨⟨orig.1.1.1,orig.1.1.2.1⟩,orig.1.2⟩,orig.2⟩,
    fun hb actual => SlotEdgeK.protected hb actual edge orig.1.1.2.2 trivial⟩,frames⟩

end Kernel.Proofs.Direct.SlotModel.HighCert.ExecValidation
