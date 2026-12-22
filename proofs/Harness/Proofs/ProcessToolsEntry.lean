import Harness.Proofs.ProcessToolsVectors
import Harness.Proofs.ProcessToolsBuffers
import Harness.Proofs.ToolsElfMain

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

namespace JobChannel.HTTPS.Agent.ProcessTools
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Kernel.Spec.Guarantees.ProcessView (FirstVisit User)
open Harness.Spec.Runtime ToolsShared

variable {r : KernelRun} {k n j : Nat} {s : CPU} {m : Ram}

def withVectors (s : CPU) (r : KernelRun) (j : Nat) : CPU :=
  { s with
    ZMM := Vector.ofFn fun i => xmmMerge ((r.state j).cpu.ZMM[i].setWidth 128) s.ZMM[i]
    MXCSR := (r.state j).cpu.MXCSR }

theorem withVectors_ready (ok : ReadyToStep s) (r : KernelRun) (j : Nat) :
    ReadyToStep (withVectors s r j) := by
  have same : (withVectors s r j).ZMM.map xmmClear = s.ZMM.map xmmClear := by
    apply Vector.ext
    intro i hi
    simp only [withVectors,Vector.getElem_map,Vector.getElem_ofFn,xmmClear_xmmMerge] <;> rfl
  exact vectorsReady ok (withVectors s r j).ZMM (r.state j).cpu.MXCSR same

theorem withVectors_xmm (s : CPU) (r : KernelRun) (j : Nat) (i : Fin 32) :
    (withVectors s r j).ZMM[i].setWidth 128 = (r.state j).cpu.ZMM[i].setWidth 128 := by
  change (withVectors s r j).ZMM[i.val].setWidth 128 = (r.state j).cpu.ZMM[i.val].setWidth 128
  simp only [withVectors,Vector.getElem_ofFn,xmmMerge_setWidth] <;> rfl

def guest (r : KernelRun) (j : Nat) : CPU :=
  withVectors { Virtual.initial home pages (fsRam r j) (Vector.replicate 16 0) (r.state j).cpu.RIP with
    GPR := (r.state j).cpu.GPR } r j

theorem guestReady (r : KernelRun) (j : Nat) : ReadyToStep (guest r j) := by
  apply withVectors_ready
  exact (Virtual.initial_ready home pages (fsRam r j) (Vector.replicate 16 0)
    (r.state j).cpu.RIP).of_fixedPart rfl rfl

theorem guestAtOfProjection (here : At r j 1 (atSlot r j)) : At r j 1 (guest r j) := by
  refine ⟨here.user,here.root,rfl,rfl,fun x hx => (here.ram x hx).trans ?_⟩
  exact (Virtual.install_read home pages (fsRam r j) x).symm

theorem guestAt (pv : ToolsView r k n)
    (lo : k ≤ j) (hi : j ≤ k+n) (user : User r.state j 1) : At r j 1 (guest r j) :=
  guestAtOfProjection (projected pv lo hi user)

theorem installed (img : SlotImage m) : SlotImage (Virtual.install home pages m) := by
  have keep (a : BitVec 64) (n i : Nat) (span : Window.Span pages a.toNat n) (lt : i < n) :
      PhysicalMemory.read (Virtual.install home pages m) (phys a + BitVec.ofNat 64 i) =
        PhysicalMemory.read m (phys a + BitVec.ofNat 64 i) := by
    have eq := Virtual.install_read home pages m (bump a i)
    rw [inSlot _ span lt,inSlot _ span lt] at eq
    exact eq
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    have span : Window.Span pages (0x100000000 : BitVec 64).toNat 0x2324 :=
      mapImage (by decide) (by decide)
    exact (keep _ _ _ span hi).trans (img.text i hi)
  · intro i hi
    have a : Area 0x100003000 0x8670 := by unfold Area; decide
    exact (keep _ _ _ (mapArea a) hi).trans (img.ro i hi)
  · intro i hi
    exact (keep _ _ _ mapCompiler hi).trans (img.compiler i hi)
  · intro x hx
    have eq := keep x 1 0 (mapArea hx) (by decide)
    change PhysicalMemory.read _ (bump (phys x) 0) = PhysicalMemory.read _ (bump (phys x) 0) at eq
    rw [bump_zero] at eq
    rw [eq]
    exact img.present _ hx

theorem firstGuest (pv : ToolsView r k n)
    (pin : r.world.elfTools = ToolsElf.image) (lo : k ≤ j) (hi : j ≤ k+n)
    (first : FirstVisit r.state 1 j) :
    let s := guest r j
    At r j 1 s ∧ Mappings (r.state j) 1 ∧ ReadyToStep s ∧
      s.RFLAGS &&& 0x3f7fd5 = (r.state j).cpu.RFLAGS &&& 0x3f7fd5 ∧ s.RIP = Startup.entry ∧
      stackPtr s = 0x103feffc0 ∧ Loaded s.external := by
  obtain ⟨_,fresh,img⟩ := firstVisit pv pin lo hi first
  refine ⟨guestAt pv lo hi first.1,firstMappings pv pin hi first,guestReady _ _,
    ?_,fresh.rip,?_,?_⟩
  · rw [fresh.flags]
    change (packFlags default ||| 2) &&& 0x3f7fd5 = 0
    decide +kernel
  · exact fresh.gpr 4 (by decide)
  · exact SlotImage.loaded (installed (m := fsRam r j) img)

end JobChannel.HTTPS.Agent.ProcessTools
