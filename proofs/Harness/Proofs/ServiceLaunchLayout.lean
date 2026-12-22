import Harness.Proofs.ServiceLaunchPage

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
namespace JobChannel.HTTPS.Agent.ServiceElf.Launch
open Kernel.Spec.Elf Kernel.Spec.PacketFilter

theorem by_bytes {a b : ByteArray} (sz : a.size = b.size)
    (eq : ∀ i, i < a.size → baByte a i = baByte b i) : a = b := by
  apply ByteArray.ext
  apply Array.ext sz
  intro i ha hb
  change i < a.size at ha
  change i < b.size at hb
  have h := eq i ha
  rw [baByte,baByte,dite_eq_left ha,dite_eq_left hb] at h
  exact h

theorem extract_byte {p : ByteArray} {a b i : Nat}
    (hi : a + i < b) (hb : b ≤ p.size) :
    baByte (p.extract a b) i = baByte p (a+i) := by
  have h : i < (p.extract a b).size := by rw [ByteArray.size_extract]; omega
  rw [baByte,baByte,dite_eq_left h,dite_eq_left (by omega),ByteArray.getElem_extract]

theorem zero_byte (n i : Nat) : baByte (Page.zeros n) i = 0 := by
  unfold baByte
  split
  · simp [Page.zeros, ByteArray.getElem_eq_getElem_data]
  · rfl

private theorem before (a b : ByteArray) (i : Nat) (h : i < a.size) :
    baByte (a ++ b) i = baByte a i := by
  have lt : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [baByte,baByte,dite_eq_left lt,dite_eq_left h,ByteArray.getElem_append_left h]

private theorem after (a b : ByteArray) (i : Nat) (h : a.size ≤ i) :
    baByte (a ++ b) i = baByte b (i-a.size) := by
  by_cases lt : i < (a ++ b).size
  · have valid : i-a.size < b.size := by rw [ByteArray.size_append] at lt; omega
    rw [baByte,baByte,dite_eq_left lt,dite_eq_left valid,ByteArray.getElem_append_right h]
  · have invalid : ¬i-a.size < b.size := by rw [ByteArray.size_append] at lt; omega
    rw [baByte,baByte,dite_eq_right lt,dite_eq_right invalid]

private theorem mac_byte (p : ByteArray) {i : Nat} (lo : 1056 ≤ i) (hi : i < 1062) :
    baByte (Page.octets (Page.card p)) (i-1056) = baByte p i := by
  have alt : i=1056 ∨ i=1057 ∨ i=1058 ∨ i=1059 ∨ i=1060 ∨ i=1061 := by omega
  rcases alt with h|h|h|h|h|h <;> subst i <;> rfl

theorem layout_iff {p : ByteArray} (h : p.size = 4096) :
    p = Page.layout Page.absent (Page.card p) ↔
      (baByte p 0 = 1 ∧ ∀ i, i < 1055 → baByte p (1+i) = 0) ∧
      (∀ i, 1062 ≤ i → i < 4096 → baByte p i = 0) := by
  let d := Page.absent
  let m := Page.card p
  let r := Page.layout d m
  have sd : d.size = 4 := rfl
  have sa := Page.sizePart (d := d) (by omega)
  have sb : (d ++ Page.zeros (1056-d.size) ++ Page.octets m).size = 1062 := by
    rw [ByteArray.size_append,sa]; rfl
  have sr : r.size = 4096 := by
    unfold r Page.layout
    rw [ByteArray.size_append,sb,Page.size_zeros]
  have tag : baByte r 0 = 1 := by
    unfold r Page.layout
    rw [before _ _ _ (by omega),before _ _ _ (by omega),before _ _ _ (by omega)]; rfl
  have pad (i : Nat) (lo : 1 ≤ i) (hi : i < 1056) : baByte r i = 0 := by
    unfold r Page.layout
    rw [before _ _ _ (by omega),before _ _ _ (by omega)]
    by_cases head : i < d.size
    · rw [before _ _ _ head]
      have opts : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases opts with rfl|rfl|rfl <;> rfl
    rw [after _ _ _ (by omega),zero_byte]
  have tail (i : Nat) (lo : 1062 ≤ i) : baByte r i = 0 := by
    unfold r Page.layout
    rw [after _ _ _ (by omega),zero_byte]
  change p = r ↔ _
  constructor
  · intro eq
    exact ⟨⟨(congrArg (fun q => baByte q 0) eq).trans tag,
      fun i hi => (congrArg (fun q => baByte q (1+i)) eq).trans (pad _ (by omega) (by omega))⟩,
      fun i lo _ => (congrArg (fun q => baByte q i) eq).trans (tail i lo)⟩
  · rintro ⟨⟨version,zero⟩,extra⟩
    refine by_bytes (h.trans sr.symm) ?_
    intro i hi
    by_cases start : i = 0
    · subst i; exact version.trans tag.symm
    by_cases endPad : i < 1056
    · have splitAt : i = 1+(i-1) := by omega
      rw [pad _ (by omega) endPad,splitAt]
      exact zero _ (by omega)
    by_cases endMac : i < 1062
    · unfold r Page.layout
      rw [before _ _ _ (by omega),after _ _ _ (by omega),sa,mac_byte p (by omega) endMac]
    rw [extra _ (by omega) (by omega),tail _ (by omega)]

end JobChannel.HTTPS.Agent.ServiceElf.Launch
