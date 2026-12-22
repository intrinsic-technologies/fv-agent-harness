import Kernel.Proofs.HighCertPublicCopy
import Kernel.Proofs.ProcRecoveryValidateFinish

namespace Kernel.Proofs.Direct.ProcRecovery
open X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader Kernel.Spec.World Kernel.Spec.Elf
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {s ret src off a d info : Addr} {n : Nat} {x : View} {Q : View → Prop} {r : RoleLoader.Role}

theorem publicPresent (run : HighCert.PublicTrack w D J n x Q) (p : Present x.ram) :
    HighCert.PublicTrack w D J n x (fun y => Q y ∧ Present y.ram) := by
  induction run with
  | done q => exact .done ⟨q,p⟩
  | @step _ u _ _ op site pub ip g _ ih =>
    exact .step site pub ip g fun sample => ih sample fun a ha =>
      effectBacked u (op.eval u sample) a (p a ha)

def workspaceLog (p : Addr) (_ : UInt8) := Workspace p

theorem workspaceOrigin {pc : Addr} {op : Form}
    (site : HighCert.Origin D workspaceLog x pc op) : HighCert.Origin D J x pc op := by
  have change : HighCert.Recorded workspaceLog x op → HighCert.Recorded J x op :=
    fun log sample p v mem out => False.elim (out (log sample p v mem out))
  cases site with
  | direct st => exact .direct st
  | memory st log => exact .memory st (change log)
  | dma st log => exact .dma st (change log)

theorem workspacePublic (run : HighCert.PublicTrack w D workspaceLog n x Q) :
    HighCert.PublicTrack w D J n x Q := by
  induction run with
  | done q => exact .done q
  | step site pub ip g _ ih => exact .step (workspaceOrigin site) pub ip g ih

theorem workspaceCopy (hw : valid w) (c : HighCopy.Caller s ret d d a a n x)
    (low : a.toNat+n ≤ 2^32) (rd : HighCopy.Stable D a n) (dst : Inside Workspace d n) :
    HighCert.PublicTrack w D J (HighCopy.cost n) x (HighCopy.Post s ret d d a n x) :=
  workspacePublic (HighCert.PublicTrack.memcpy c (.low hw low)
    (.low hw (by have := dst.1; omega)) rd (HighCopy.input_stable (dst.mono fun _ => .inl))
    (fun i hi _ _ => dst.byte i hi))

namespace Source

theorem copyPublic (hw : valid w) (h : Caller s src off n x) (d : Module w r src x.ram)
    (fit : off.toNat + n ≤ (r.bytes w).size) (p : Present x.ram) :
    HighCert.PublicTrack w D J (cost n) x (Copied s (r.source+off) n x) := by
  have bytes : FileBytes x.ram (r.source + off) (r.bytes w) off.toNat n := by
    have b := (FileBytes.source d.image.contents).sub off.toNat n fit
    simpa only [Nat.zero_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] using b
  unfold cost
  refine (HighCert.PublicTrack.ofDirect (prepare h d fit)).bind fun y c => ?_
  have input := Input.boot h d.image fit
  have rd : HighCopy.Stable D (r.source+off) n :=
    fun i hi dma => (input.stable i hi dma).elim
  refine (workspaceCopy (D := D) (J := J) hw (c.caller h input bytes p)
    (by have := input.area.1; omega) rd h.copyArea.2.2).bind fun _ post => ?_
  exact HighCert.PublicTrack.ofDirect (finishCopy h c input post)

theorem bootPublic (hw : valid w) (h : Caller s src off n x) (d : Module w r src x.ram)
    (p : Present x.ram) (start : off.toNat = baU64LE (r.bytes w) 32)
    (len : n = 56 * elfPhCount (r.bytes w)) :
    HighCert.PublicTrack w D J (cost n) x (fun y => Copied s (r.source+off) n x y ∧
      TableBytes y.ram (r.bytes w)) := by
  have fit : off.toNat + n ≤ (r.bytes w).size := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,table,_⟩ := d.image.elf
    rw [start,len,Nat.mul_comm 56]
    exact table
  have bytes : FileBytes x.ram (r.source + off) (r.bytes w) (baU64LE (r.bytes w) 32) n := by
    have t := (source_ranges d.image.contents d.image.elf).2
    rw [← start,← len,BitVec.ofNat_toNat,BitVec.setWidth_eq] at t
    rw [← start]
    exact t
  refine (copyPublic (D := D) (J := J) hw h d fit p).weaken fun y result => ⟨result,?_⟩
  unfold TableBytes
  rw [← len]
  exact result.file bytes

end Source

namespace Validate

theorem copyHeaderPublic (hw : valid w) (h : Caller s ret src info x)
    (d : Source.Module w r src x.ram) (p : Present x.ram) :
    HighCert.PublicTrack w D J headerCost x (fun z => Read s src info x z ∧ HeaderBytes z.ram (r.bytes w)) := by
  unfold headerCost
  refine (HighCert.PublicTrack.ofDirect (directPresent (prepare h d) p)).bind ?_
  rintro y ⟨c,pp⟩
  have after := h.moduleAfter (c.preserved h) d
  have hi := r.bounds.2.2.2
  have dst : Inside Workspace elfEhdrAddr 64 := by
    change Inside Workspace 0x629580 64
    direct_bounds
  have copy := workspaceCopy (D := D) (J := J) hw (c.caller h after pp)
    (by omega) (HighCopy.module_stable (by omega)) dst
  exact copy.weaken fun _ u => postCopy h c after u

end Validate
end Kernel.Proofs.Direct.ProcRecovery
