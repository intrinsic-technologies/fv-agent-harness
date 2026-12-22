import Harness.Proofs.ProcessSlotService
import Harness.Proofs.ProcessToolsVectors
import Harness.Proofs.Virtual.Initial
import Harness.Proofs.Virtual.Populate

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Slot.ProcessLaunch
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.CoreTransfer JobChannel.Broker.Linked.Binary
open Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessSlotTransport (Agree serviceBase Tracked flagBits)
open _root_.Harness.Proofs.KernelSupport.LifterPaging (mapped_read)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k : Nat} {x : PlatformState} {ip sp : BitVec 64}

private def baseCPU (x : PlatformState) : CPU :=
  { Virtual.initial home pages x.cpu.external (Vector.replicate 16 0) x.cpu.RIP with
    GPR := x.cpu.GPR }

def serviceGuest (x : PlatformState) : CPU :=
  { baseCPU x with
    ZMM := Vector.ofFn fun i => xmmMerge (x.cpu.ZMM[i].setWidth 128) (baseCPU x).ZMM[i]
    MXCSR := x.cpu.MXCSR }

theorem guestReady (x : PlatformState) : ReadyToStep (serviceGuest x) := by
  have ready : ReadyToStep (baseCPU x) :=
    (Virtual.initial_ready home pages x.cpu.external (Vector.replicate 16 0)
      x.cpu.RIP).of_fixedPart rfl rfl
  apply ProcessTools.vectorsReady ready
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_map,Vector.getElem_ofFn,xmmClear_xmmMerge] <;> rfl

private theorem sameFlag {f g : BitVec 64} {known : Nat → Bool} {i : Nat}
    (eq : f &&& 0x3f7fd5 = g &&& 0x3f7fd5) (tracked : Tracked known i) :
    f.getLsbD i = g.getLsbD i := by
  have live := tracked.1
  have mask : (0x3f7fd5 : BitVec 64).getLsbD i = true := by
    simp only [flagBits,List.mem_cons,List.not_mem_nil,or_false] at live
    rcases live with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have bit := congrArg (fun w : BitVec 64 => w.getLsbD i) eq
  simpa only [BitVec.getLsbD_and,mask,Bool.and_true] using bit

theorem guestAgree (fresh : Fresh x ip sp) (known : Nat → Bool) :
    Agree 0 known (serviceGuest x) x := by
  refine ⟨⟨rfl,fun _ => rfl,?_,?_,rfl⟩,?_⟩
  · intro i tracked
    apply sameFlag _ tracked
    rw [fresh.flags]
    change (packFlags default ||| 2) &&& 0x3f7fd5 = 0
    decide +kernel
  · intro g
    simp only [serviceGuest,Vector.getElem_ofFn,xmmMerge_setWidth] <;> rfl
  · intro v hv
    exact (Virtual.install_read home pages x.cpu.external _).trans
      ((Agree.lifted serviceBase known x).bytes v hv)

private theorem samePhys (m : Ram) (a : BitVec 64) (h : Window.IsMapped pages a.toNat) :
    PhysicalMemory.read (Virtual.install home pages m) (phys a) =
      PhysicalMemory.read m (phys a) := by
  have map : (Window.view home pages).vaToPa a = some (phys a) :=
    Window.translates.mpr ⟨h,rfl⟩
  have eq := Virtual.install_read home pages m a
  rw [mapped_read _ map,mapped_read _ map] at eq
  exact eq

private theorem sameBytes (m : Ram) {a : BitVec 64} {n i : Nat} (area : Area a n) (hi : i < n) :
    PhysicalMemory.read (Virtual.install home pages m) (bump (phys a) i) =
      PhysicalMemory.read m (bump (phys a) i) := by
  have eq := Virtual.install_read home pages m (bump a i)
  rw [inSlot _ area hi,inSlot _ area hi] at eq
  exact eq

private theorem guestLoads {m : Ram} (h : Loads m) :
    Loads (Virtual.install home pages m) := by
  have read (a : BitVec 64) (lo : 0x100027000 ≤ a.toNat) (hi : a.toNat < 0x1013e8520) :=
    samePhys m a ((show Area a 1 from .inl (by omega)).span 0 (by decide))
  constructor
  · intro a lo hi
    exact (read a lo (by omega)).trans (h.ro a lo hi)
  · intro a lo hi
    exact (read a (by omega) (by omega)).trans (h.data a lo hi)
  · intro a lo hi
    exact (read a (by omega) hi).trans (h.zero a lo hi)

theorem Begin.guest (h : Begin r k) (image : r.world.elfService = ServiceElf.image)
    (fresh : Fresh (r.state k) ip sp) : ServiceGuest r k (serviceGuest (r.state k)) := by
  have stack : stackPtr (serviceGuest (r.state k)) = 0x103feffc0 := h.sp
  refine ⟨guestAgree fresh,⟨image,?_,?_,?_,guestReady _,h.start,?_,?_,?_⟩,
    guestLoads h.data,stack⟩
  · intro i hi
    exact (sameBytes _ (show Area 0x100000000 0x26d6b by unfold Area; decide) hi).trans
      (h.text i hi)
  · intro a mapped
    change (PhysicalMemory.read (Virtual.install home pages (r.state k).cpu.external)
      (phys a)).isSome
    rw [samePhys _ _ mapped]
    exact h.live a mapped
  · intro i hi
    rw [← phys_start]
    exact sameBytes _ (show Area Launch.Machine.srcAddr 4096 by unfold Area; decide) hi
  · rw [stack]; unfold Area; decide
  · unfold Code.aligned; rw [stack]; decide
  · unfold Code.aligned; rw [stack]; decide

end JobChannel.HTTPS.Agent.ServiceElf.Slot.ProcessLaunch
