import Kernel.Proofs.SlotSupervisor
import Kernel.Proofs.TableFrame
import X86Proofs.Step.Memory

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

structure Access (inst : Bindings) (s : BusCpu) : Prop where
  machine : Walk.Machine inst s
  flat : FlatCode64 s.CS
  cpl : 0 ≤ s.CPL ∧ s.CPL ≤ 3
  debug : s.DR7 = 0x400
  boot : BootPT.Ready s.external.ram
  root : s.CR3 = 0x1a00000 ∨
    ∃ i, s.CR3 = c6iMetalLayout.slotPml4 i ∧ SlotSupervisor.Branch s.external.ram i

variable {i : Fin 16} {s t : BusCpu} {m n : Ram} {p : Addr}

theorem branch_frame (h : SlotSupervisor.Branch m i)
    (hf : Frame (c6iMetalLayout.slotTables i).contains m n) : SlotSupervisor.Branch n i := by
  have inside (page : Nat) (hp : page < 67) (j : Nat) (hj : j < 8) :
      (c6iMetalLayout.slotTables i).contains (SlotMap.cell i page 0 + BitVec.ofNat 64 j) := by
    obtain ⟨eq,hi⟩ := SlotMap.cell_geometry i hp 0
    change (c6iMetalLayout.slotPml4 i).toNat ≤ _ ∧ _ < (c6iMetalLayout.slotPml4 i).toNat + 0x48000
    rw [addr_sum _ _ (by omega)]
    omega
  exact ⟨h.root.frame hf (inside 0 (by decide)), h.ptr.frame hf (inside 1 (by decide))⟩

def Visible (i : Fin 16) (p : Addr) : Prop :=
  BootPT.used p ∨ (c6iMetalLayout.slotTables i).contains p ∨ (DescriptorTables c6iMetalLayout).contains p

variable [inst : Bindings]

theorem Access.transfer (h : Access inst s) (eq : fixedPart t = fixedPart s)
    (hf : Frame BootPT.area s.external.ram t.external.ram) : Access inst t := by
  have cs : t.CS = s.CS := congrArg (·.CS) eq
  have priv : t.CPL = s.CPL := congrArg (·.CPL) eq
  have root : t.CR3 = s.CR3 := congrArg (·.CR3) eq
  refine ⟨h.machine.transfer eq,cs ▸ h.flat,priv ▸ h.cpl,
    Eq.trans (congrArg (·.DR7) eq) h.debug,h.boot.keep (hf.mono fun _ hp => hp.area),?_⟩
  rw [root]
  rcases h.root with boot | ⟨i,cr,branch⟩
  · exact .inl boot
  · exact .inr ⟨i,cr,branch.frame hf⟩

theorem Access.same (h : Access inst s) (eq : fixedPart t = fixedPart s)
    (he : t.external = s.external) : Access inst t :=
  h.transfer eq (by rw [he]; exact Frame.refl _)

theorem Access.other (h : Access inst s) (cr : s.CR3 = c6iMetalLayout.slotPml4 i)
    (u : Uart.Bus) (hf : Frame (Visible i) s.external.ram u.ram) :
    Access inst {s with external := u} := by
  have mach : Walk.Machine inst {s with external := u} := h.machine.transfer rfl
  refine ⟨mach,h.flat,h.cpl,h.debug,h.boot.keep (hf.mono fun _ hp => .inl hp),?_⟩
  rcases h.root with boot | ⟨j,root,branch⟩
  · exact .inl boot
  · have ji : j = i := Classical.byContradiction fun ne =>
      c6iMetalLayout_valid.slotPml4Distinct j i ne (root.symm.trans cr)
    subst j
    exact .inr ⟨i,cr,branch_frame branch (hf.mono fun _ hp => .inr (.inl hp))⟩

theorem Access.low (h : Access inst s) {l : Address_Translation} (hs : Walk.Supervisor l)
    (kind : Memory_Access_Type) (lo : 0x100000 ≤ l.linear_address.toNat)
    (hi : l.linear_address.toNat < 2^30) :
    (Translate l kind).run s = (.ok (Walk.wb l l.linear_address),s) := by
  rcases h.root with boot | ⟨i,cr,branch⟩
  · exact Walk.identity h.machine boot h.boot hs kind lo hi
  · exact SlotSupervisor.identity h.machine cr h.boot branch hs kind lo hi

theorem Access.physical (h : Access inst s) (l : Address_Translation)
    (kind : Memory_Access_Type) (count : Nat) (hn : l.num_bytes = count) (hp : 0 < count)
    (cpl : 0 ≤ l.translation_cpl ∧ l.translation_cpl ≤ 3) (hs : Walk.Supervisor l)
    (lo : 0x100000 ≤ l.linear_address.toNat) (hi : l.linear_address.toNat + count ≤ 2^30) :
    ∃ p, (Translate_Linear_To_Physical.interpreted l kind).run s = (.ok p,s) ∧
      IdentityAccess p l.linear_address count := by
  have hid := identityAccess_dataPhysical l count hn cpl
  have pos : 0 < l.num_bytes := by omega
  unfold dataPhysical at hid
  split at hid
  · rename_i cross
    have hb : (secondPageAccess l).linear_address.toNat =
        l.linear_address.toNat + (4096 - l.linear_address.toNat % 4096) := by
      change (BitVec.add l.linear_address (BitVec.ofInt 64 (pageHeadBytes l.linear_address))).toNat = _
      rw [pageHeadBytes_eq, BitVec.ofInt_natCast]
      exact addr_sum l.linear_address (4096 - l.linear_address.toNat % 4096) (by omega)
    have first : Walk.Supervisor (firstPageAccess l) := ⟨hs.priv, hs.shadow⟩
    have second : Walk.Supervisor (secondPageAccess l) := ⟨hs.priv, hs.shadow⟩
    have ha := h.low first kind lo (show l.linear_address.toNat < 2^30 by omega)
    have hd := h.low second kind (by omega) (by omega)
    refine ⟨_, Walk.cross h.machine.cr0 pos cross ha hd, ?_⟩
    exact ⟨hid.cpl, hid.split, hid.byte, hid.writeBack⟩
  · have ht := h.low hs kind lo (by omega)
    refine ⟨_, Walk.single h.machine.cr0 pos (by omega) ht, ?_⟩
    exact ⟨hid.cpl, hid.split, hid.byte, hid.writeBack⟩

end Kernel.Proofs.Direct.RunNmi
