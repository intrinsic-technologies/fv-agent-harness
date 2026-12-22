import Kernel.Proofs.IngressRunPublic
import Kernel.Proofs.IngressRunControl
import Kernel.Proofs.NicBarLive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1250000

variable {w : InitialWorld} {e : PlatformEnv} {rx : Rx} {sig : SignalSchedule}
  {b a x y c : PlatformState} {i k : Nat} {o : StepObs} {J : Strengthening} {t : BusCpu}
  {p pc next base : Addr} {off : Nat} {src : NicBar.Source} {r : BitVec 5}

omit [Kernel.Proofs.NetworkConfig] in
theorem above_public (lo : 0x1a00000 ≤ p.toNat) : ¬ Excluded p := by
  rintro (⟨dma,_⟩ | ⟨stack,_⟩ | ⟨_,cq,_⟩)
  · exact Nat.not_lt.mpr lo dma.2
  · change _ ∧ p.toNat < 0x1209000 at stack
    omega
  · change p.toNat < 0x1606000 at cq
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem barKeep (word : NicBar.Word p) (m : Ram) (v : BitVec 32) :
    Frame Excluded m (memStore m p v) := by
  intro q hq
  apply memStore_getElem?_of_ne
  intro j hj eq
  apply above_public _ hq
  have := word.lo
  have := word.hi
  have he := congrArg BitVec.toNat eq
  rw [addr_sum _ _ (by omega)] at he
  omega

theorem barIssue (site : NicBar.At pc next r base off src)
    (h : NicBar.Ready w e a) (clear : ¬ Resume.Pending a)
    (ip : a.cpu.RIP = pc) (reg : (view a).reg r = base) (bus : BusStep e a t) :
    PublicIssue e a t := by
  letI : Bindings := bindAt e a
  let s := input e a
  have cpu : CpuInput s := h.cpu.cpuInput clear
  intro m status same
  let other : Uart.Bus := ⟨m,status,[],[]⟩
  have frame : Frame Support s.external.ram other.ram :=
    fun p hp => same p (support_public _ hp)
  have tables := frame.mono (Q := BootPT.area) fun _ hp => .inr (.inl hp)
  have mem : NicBar.Backed other.ram := by
    intro p lo hi
    have eq : peek other.ram p = peek a.cpu.external p := same p (above_public (by omega))
    rw [eq]
    exact h.backed p lo hi
  obtain ⟨x,hx,bx,rx⟩ := site.raw cpu h.root h.boot h.slots h.backed ip reg
  have eq := RunSecurity.bus_unique bus (show BusStep e a x from hx)
  subst t
  obtain ⟨y,hy,by',ry⟩ := site.raw (cpu.alternate other frame) h.root (h.boot.frame tables)
    (h.slots.frame tables) mem ip reg
  have left := site.bus rx
  have right := site.bus ry
  rw [src.alternate] at right
  rw [NicBar.effect_alternate] at ry
  have ram : Frame (fun p => ¬ Excluded p) s.external.ram other.ram := same
  refine ⟨y,hy,⟨rx.full ry (bx.trans by'.symm),?_,?_⟩,?_,?_⟩
  · rw [left,right]; rfl
  · rw [left,right]
    exact fun p hp => (ram.storeBoth (NicBar.ptr off) (src.value (project s)) p hp).symm
  · rw [right]
    exact barKeep site.word _ _
  · rw [left,right]; rfl

open Kernel.Proofs.Checked.Ena
open scoped Kernel.Proofs.Direct.Service
openEnaInternals

end Kernel.Proofs.Direct.RunIngress
