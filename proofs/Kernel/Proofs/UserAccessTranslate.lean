import Kernel.Proofs.UserAccessDevice
import Kernel.Proofs.UserAccessDeny
import Kernel.Proofs.UserAccessMapped
import Kernel.Proofs.UserAccessSplit

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

structure Attempt (inst : Bindings) (m : Ram) (i : Fin 16) (s : BusCpu) : Prop where
  machine : Walk.Machine inst s
  root : s.CR3 = c6iMetalLayout.slotPml4 i
  frame : Frame (UserState.Reads i) m s.external.ram

variable [inst : Bindings] {m : Ram} {i : Fin 16} {l : Address_Translation}

theorem Tables.translate (h : Tables m i) (hu : User l) (access : Memory_Access_Type) :
    (∃ reason : Bool, ∀ s : BusCpu, Attempt inst m i s →
      (Translate l access).run s = (.error (pf l.linear_address access reason),s)) ∨
    (∃ p, Page i l.linear_address p ∧ ∀ s : BusCpu, Attempt inst m i s →
      (Translate l access).run s = (.ok (userWB l p),s)) := by
  cases h.route l.linear_address with
  | miss path =>
    refine .inl ⟨true,fun s hs => UserAccess.absent hs.machine hu access ?_⟩
    rw [hs.root]
    exact path _ hs.frame
  | deny path =>
    refine .inl ⟨false,?_⟩
    intro s hs
    obtain ⟨p,d,hp⟩ := path _ hs.frame
    rw [← hs.root] at hp
    exact kernel hs.machine hu access hp
  | hit p page path =>
    refine .inr ⟨p,page,fun s hs => mapped hs.machine hu access ?_ page.ram⟩
    rw [hs.root]
    exact path _ hs.frame

theorem Tables.single (h : Tables m i) (hu : User l) (access : Memory_Access_Type)
    (hn : 0 < l.num_bytes) (fit : (l.linear_address.toNat : Int) % 4096 + l.num_bytes ≤ 4096) :
    (∃ reason : Bool, ∀ s : BusCpu, Attempt inst m i s →
      (Translate_Linear_To_Physical.interpreted l access).run s =
        (.error (pf l.linear_address access reason),s)) ∨
    (∃ p, Page i l.linear_address p ∧ ∀ s : BusCpu, Attempt inst m i s →
      (Translate_Linear_To_Physical.interpreted l access).run s =
        (.ok (singleTranslation l (userWB l p)),s)) := by
  rcases h.translate hu access with ⟨reason,fail⟩ | ⟨p,page,run⟩
  · exact .inl ⟨reason,fun s hs => singleError hs.machine.cr0 hn fit (fail s hs)⟩
  · exact .inr ⟨p,page,fun s hs => Walk.single hs.machine.cr0 hn fit (run s hs)⟩

theorem Tables.cross (h : Tables m i) (hu : User l) (access : Memory_Access_Type)
    (hn : 0 < l.num_bytes) (cross : 4096 < (l.linear_address.toNat : Int) % 4096 + l.num_bytes) :
    (∃ (v : Addr) (reason : Bool), ∀ s : BusCpu, Attempt inst m i s →
      (Translate_Linear_To_Physical.interpreted l access).run s =
        (.error (pf v access reason),s)) ∨
    (∃ p q, Page i l.linear_address p ∧ Page i (secondPageAccess l).linear_address q ∧
      ∀ s : BusCpu, Attempt inst m i s →
      (Translate_Linear_To_Physical.interpreted l access).run s =
        (.ok (splitTranslation l (userWB (firstPageAccess l) p) (userWB (secondPageAccess l) q)),s)) := by
  have first : User (firstPageAccess l) := ⟨hu.priv,hu.shadow⟩
  have second : User (secondPageAccess l) := ⟨hu.priv,hu.shadow⟩
  rcases h.translate first access with ⟨reason,fail⟩ | ⟨p,page,run⟩
  · exact .inl ⟨_,reason,fun s hs => firstError hs.machine.cr0 hn cross (fail s hs)⟩
  rcases h.translate second access with ⟨reason,fail⟩ | ⟨q,other,next⟩
  · exact .inl ⟨_,reason,fun s hs => secondError hs.machine.cr0 hn cross (run s hs) (fail s hs)⟩
  · exact .inr ⟨p,q,page,other,fun s hs => Walk.cross hs.machine.cr0 hn cross (run s hs) (next s hs)⟩

end Kernel.Proofs.Direct.UserAccess
