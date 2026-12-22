import Kernel.Spec.Machine.Virtual
import Harness.Proofs.Window.Physical

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Startup.Virtual
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Kernel.Spec.Layout
open JobChannel.Startup.RingThree JobChannel.Startup.Window
open X86.Machine.Bindings.PhysicalAccess
variable {a : Home} {live : Present}

private theorem byte_address (l ph : Address_Translation) (i : Nat) :
    physicalByteAddress (rebase l ph) i =
      BitVec.add l.linear_address (BitVec.ofNat 64 i) := by
  let x : BitVec 64 := l.linear_address
  let k := ph.translation1.size_in_bytes.toNat
  change (if ph.is_split_access && i ≥ k then
      x + BitVec.ofNat 64 k + BitVec.ofNat 64 (i-k) else x + BitVec.ofNat 64 i)
        = x + BitVec.ofNat 64 i
  split
  · rename_i yes
    have ge := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp yes).2
    rw [BitVec.add_assoc,BitVec.ofNat_add_ofNat,Nat.add_sub_cancel' ge]
  · rfl

theorem identity {l ph : Address_Translation} {n : Nat}
    (p : IdentityAccess ph (Window.base a l.linear_address.toNat) n) :
    IdentityAccess (rebase l ph) l.linear_address n :=
  ⟨p.cpl,p.split,byte_address l ph,p.writeBack⟩

theorem lookup {l ph : Address_Translation} {n : Nat}
    (p : IdentityAccess ph (Window.base a l.linear_address.toNat) n)
    (sp : Span live l.linear_address.toNat n) (i : Nat) (hi : i < n) :
    (view a live).vaToPa (physicalByteAddress (rebase l ph) i) =
      some (physicalByteAddress ph i) := by
  rw [(identity p).byte,p.byte]
  exact reaches_byte a sp hi

variable [Bindings]
variable {s : Cpu a live} {l ph : Address_Translation} {mode : Memory_Access_Type}

theorem walked (tr : (Translate_Linear_To_Physical l mode).run (hardware s) =
    (.ok ph,hardware s)) :
    (Translate_Linear_To_Physical.interpreted l mode).run s = (.ok (rebase l ph),s) := by
  change (let (r,t) := (Translate_Linear_To_Physical l mode).run (hardware s)
          (r.map (rebase l), lifted (view a live) t)) = _
  rw [tr]
  rfl

theorem translate (r : Window.Ready a live (hardware s)) (l : Address_Translation)
    (mode : Memory_Access_Type) (n : Nat) (size : l.num_bytes = n)
    (pos : 0 < n) (bound : n ≤ 4096) (shadow : l.is_shadow_stack_access = false)
    (cpl : l.translation_cpl = 3) (explicit : l.is_implicit_supervisor_mode_access = false)
    (sp : Span live l.linear_address.toNat n) :
    ∃ ph, (Translate_Linear_To_Physical l mode).run (hardware s) = (.ok ph,hardware s) ∧
      (Translate_Linear_To_Physical.interpreted l mode).run s = (.ok (rebase l ph),s) ∧
      IdentityAccess (rebase l ph) l.linear_address n ∧
      ∀ i < n, (view a live).vaToPa (physicalByteAddress (rebase l ph) i) =
        some (physicalByteAddress ph i) := by
  obtain ⟨ph,tr,h⟩ := data_access r.image r.cap r.ctl r.wb l mode n size pos bound
    shadow cpl explicit sp
  exact ⟨ph,tr,walked tr,identity h,lookup h sp⟩

end JobChannel.Startup.Virtual
