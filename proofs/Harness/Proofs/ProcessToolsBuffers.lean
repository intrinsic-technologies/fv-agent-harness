import Harness.Proofs.ProcessToolsLaunch

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ProcessTools
open X86.Machine Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable
open Kernel.Spec.Elf Kernel.Spec.Guarantees.ProcessView
open JobChannel.Startup JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.CoreTransfer (bump Resident)
open ToolsShared ToolsArgs Harness.Spec.Runtime
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n j : Nat} {x y : PlatformState} {p : Fin 16}
  {s : CPU} {a : BitVec 64} {bs : Bytes} {out : BitVec 64 → Prop}

def Mappings (x : PlatformState) (p : Fin 16) : Prop :=
  ∀ a : BitVec 64, Window.IsMapped pages a.toNat →
    userByteAddress x.cpu.external p a.toNat true (KernelRamfs.userByte p a 0)

theorem Mappings.frame (maps : Mappings x p) (h : Frame p x y out) : Mappings y p :=
  fun a live => (h.mappings _ _ _).mp (maps a live)

theorem initialMappings (win : InitialWindow x.cpu.external p ToolsElf.image) : Mappings x p := by
  intro a live
  obtain ⟨low,high,page⟩ := live
  change 2^32 ≤ a.toNat at low
  change a.toNat < 2^32 + 2^26 at high
  have h := (win.resident (a.toNat-2^32) (by omega) ((present_iff _).mpr page)).1
  rw [show USER_VA_BASE + (a.toNat - 2^32) = a.toNat by unfold USER_VA_BASE; omega] at h
  rw [KernelRamfs.userByte,Nat.add_zero]
  exact h

theorem firstMappings (pv : ToolsView r k n)
    (pin : r.world.elfTools = ToolsElf.image) (hi : j ≤ k+n)
    (first : FirstVisit r.state 1 j) : Mappings (r.state j) 1 := by
  have win := pv.launch.window 1 (by decide)
  rw [show image r.world 1 = ToolsElf.image from pin] at win
  exact (initialMappings win).frame (pv.launch.initial 1 (by decide) j hi first).2

private theorem index {i : Nat} (span : Window.Span pages a.toNat n) (lt : i < n) :
    Window.IsMapped pages (bump a i).toNat ∧
    (bump a i).toNat = a.toNat+i ∧
    KernelRamfs.userByte p (bump a i) 0 = KernelRamfs.userByte p a i := by
  have low : 2^32 ≤ a.toNat := by simpa only [Nat.add_zero] using (span 0 (by omega)).1
  have high : a.toNat+i < 2^32+2^26 := (span i lt).2.1
  have eq := bump_nat a i (by omega)
  refine ⟨by rw [eq]; exact span i lt,eq,?_⟩
  rw [KernelRamfs.userByte,KernelRamfs.userByte,eq,Nat.add_zero,
    show a.toNat+i-2^32 = a.toNat-2^32+i by omega]

theorem virtual_iff (here : At r j p s) (span : Window.Span pages a.toNat bs.length) :
    Resident s.external a bs ↔ KernelRamfs.UserBytes (fsRam r j) p a bs := by
  constructor
  · intro data i hi
    obtain ⟨live,_,eq⟩ := index (p := p) span hi
    refine ⟨?_,(span i hi).2.1,?_⟩
    · simpa only [Nat.add_zero] using (span 0 (by omega)).1
    rw [← eq,here.ram _ live]
    exact data i hi
  · intro data i hi
    obtain ⟨live,_,eq⟩ := index (p := p) span hi
    rw [← here.ram _ live,eq]
    exact (data i hi).2.2

theorem observable_iff (maps : Mappings x p) (span : Window.Span pages a.toNat bs.length) :
    KernelRamfs.UserBytes x.cpu.external p a bs ↔ BytesAt x p a.toNat bs := by
  constructor
  · intro data i hi
    obtain ⟨live,off,eq⟩ := index (p := p) span hi
    have h := maps _ live
    rw [off,eq] at h
    exact ⟨true,_,h,(data i hi).2.2⟩
  · intro data i hi
    obtain ⟨live,off,eq⟩ := index (p := p) span hi
    obtain ⟨_,_,mapped,rd⟩ := data i hi
    have h := maps _ live
    rw [off,eq] at h
    refine ⟨?_,(span i hi).2.1,?_⟩
    · simpa only [Nat.add_zero] using (span 0 (by omega)).1
    rw [physical h mapped,rd]

theorem buffer_iff (here : At r j p s) (maps : Mappings (r.state j) p)
    (area : Area a bs.length) :
    Resident s.external a bs ↔ BytesAt (r.state j) p a.toNat bs :=
  (virtual_iff here (mapArea area)).trans (observable_iff maps (mapArea area))

theorem preserve (unchanged : Unchanged p x y) {v : Nat}
    (data : BytesAt x p v bs) : BytesAt y p v bs := by
  intro i hi
  obtain ⟨w,pa,walk,rd⟩ := data i hi
  exact ⟨w,pa,(unchanged.mappings _ _ _).mp walk,
    (unchanged.bytes _ (userByteAddress_in_slot walk) (fun h => h)).trans rd⟩

end JobChannel.HTTPS.Agent.ProcessTools
