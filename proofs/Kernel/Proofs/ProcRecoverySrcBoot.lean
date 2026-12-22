import Kernel.Proofs.ProcRecoverySrcDispatch
import Kernel.Proofs.ProcRecoverySrcTransfer
import Kernel.Proofs.ProcRecoveryStaged

namespace Kernel.Proofs.Direct.ProcRecovery.Source
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
open Kernel.Spec.World Kernel.Spec.Elf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

structure Module (w : InitialWorld) (r : RoleLoader.Role) (src : Addr) (m : Ram) : Prop where
  image : RoleLoader.Image w r m
  kind : elfSrcKind m src = 0
  pa : elfSrcPa m src = r.source
  size : (elfSrcSize m src).toNat = (r.bytes w).size

variable {s src off a : Addr} {n : Nat} {x y : View}
variable {w : InitialWorld} {r : RoleLoader.Role} {m m' : Ram}

theorem Module.frame (d : Module w r src m)
    (im : Frame (RoleLoader.Region r) m m')
    (words : Frame (Window src.toNat 24) m m')
    (low : 0x100000 ≤ src.toNat) (high : src.toNat + 24 ≤ 2^30) : Module w r src m' := by
  have area : Inside (Window src.toNat 24) src 24 := ⟨high,low,fun _ l u => ⟨l,u⟩⟩
  have kind : Inside (Window src.toNat 24) src 4 :=
    ⟨by omega,low,fun _ l u => ⟨l,by omega⟩⟩
  refine ⟨d.image.frame im,?_,?_,?_⟩
  · exact (words.load (n := 32) kind).trans d.kind
  · exact (words.load (n := 64) (area.sub 8 8 (by decide))).trans d.pa
  · exact (congrArg BitVec.toNat (words.load (n := 64) (area.sub 16 8 (by decide)))).trans d.size

theorem prepare (h : Caller s src off n x) (d : Module w r src x.ram)
    (fit : off.toNat + n ≤ (r.bytes w).size) :
    Cert 28 x (Copy s (r.source + off) n x) := by
  have f : off.toNat + n ≤ (elfSrcSize x.ram src).toNat := d.size.symm ▸ fit
  have area := Input.boot h d.image fit
  have small : (r.source+off).toNat < 2^32 := by have := area.area.1; omega
  refine (dispatch h).bind (m := 11) fun y u => copyArgs h ?_ ?_ small
  · simpa [next,d.kind] using u.ready h f
  · rw [d.pa,BitVec.add_comm]

def cost (n : Nat) := 28 + (HighCopy.cost n + 5)

theorem copy (h : Caller s src off n x) (d : Module w r src x.ram)
    (fit : off.toNat + n ≤ (r.bytes w).size) (p : Present x.ram) :
    HighCert.Cert (cost n) x (Copied s (r.source+off) n x) := by
  have bytes : FileBytes x.ram (r.source + off) (r.bytes w) off.toNat n := by
    have b := (FileBytes.source d.image.contents).sub off.toNat n fit
    simpa only [Nat.zero_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] using b
  unfold cost
  refine (HighCert.Cert.ofDirect (prepare h d fit)).bind fun y c => ?_
  exact transfer h c (Input.boot h d.image fit) bytes p

end Kernel.Proofs.Direct.ProcRecovery.Source
