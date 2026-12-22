import Harness.Proofs.ServiceHistoryFieldControl

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Field
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {stop pc : Nat} {p : Word} {allow : Bool} {r : Option Bytes} {ch : UInt8}

variable [StackModel σ] [Separate σ]

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] [StackModel σ] [Separate σ] in
private theorem noEscape (slash : eat xs [92] = none) (quote : eat xs [34] = none)
    (control : eat xs [117,48,48] = none) : unescape xs = none := by
  unfold unescape
  split
  · rename_i rest
    have eq : eat (92 :: rest) [92] = some rest := eat_iff.mpr rfl
    rw [eq] at slash; contradiction
  · rename_i rest
    have eq : eat (34 :: rest) [34] = some rest := eat_iff.mpr rfl
    rw [eq] at quote; contradiction
  · rename_i hi lo rest
    have eq : eat (117 :: 48 :: 48 :: hi :: lo :: rest) [117,48,48] =
        some (hi :: lo :: rest) := eat_iff.mpr rfl
    rw [eq] at control; contradiction
  · rfl

theorem escapeLong (h : Run s t 0x2b16 stop n k allow xs)
    (slash : eat xs [92] = none) (quote : eat xs [34] = none) :
    Outcome s stop n k allow (unescape xs) := by
  obtain ⟨a,pa,ga⟩ := at2b16 h.toSite.start
  have ha := h.write pa ga
  obtain ⟨b,pb,gb⟩ := at2b19 pa.toSite.start
  have hb := ha.write pb gb
  obtain ⟨c,pc,gc⟩ := at2b20 pb.toSite.start
  have hc := hb.write pc gc
  obtain ⟨d,hd,value⟩ := hc.literal (Nat.lt_of_lt_of_le (by decide) h.wide) (at2b25 pc.toSite)
    (by rw [gc,gb,ga]; exact h.regs.cur) stringImage.2.2.1
    (by rw [gc,gb]; rfl) (by rw [dword,gc]; rfl)
  obtain ⟨e,pe,ge,fe⟩ := at2b2a hd.toSite.start
  obtain ⟨u,pu,gu⟩ := at2b2c pe
  rw [fe,dword,value] at pu
  have next := hd.same pu (gu.trans ge)
  cases eq : eat xs [117,48,48] with
  | none =>
    rw [eq] at next
    rw [noEscape slash quote eq]
    exact next.fail
  | some ys =>
    rw [eq] at next
    rw [eat_iff.mp eq]
    have long : unescape ([117,48,48] ++ ys) = decodePair ys := by
      cases ys with
      | nil => rfl
      | cons a rest => cases rest <;> rfl
    rw [long]
    exact afterU00 next

theorem escapeQuote (h : Run s t 0x2af0 stop n k allow xs)
    (slash : eat xs [92] = none) :
    Outcome s stop n k allow (unescape xs) := by
  obtain ⟨a,pa,ga⟩ := at2af0 h.toSite.start
  have ha := h.write pa ga
  obtain ⟨b,pb,gb⟩ := at2af3 pa.toSite.start
  have hb := ha.write pb gb
  obtain ⟨c,pc,gc⟩ := at2afa pb.toSite.start
  have hc := hb.write pc gc
  obtain ⟨d,hd,value⟩ := hc.literal (Nat.lt_of_lt_of_le (by decide) h.wide) (at2aff pc.toSite)
    (by rw [gc,gb,ga]; exact h.regs.cur) stringImage.1
    (by rw [gc,gb]; rfl) (by rw [dword,gc]; rfl)
  obtain ⟨e,pe,ge,fe⟩ := at2b04 hd.toSite.start
  obtain ⟨u,pu,gu⟩ := at2b06 pe
  rw [fe,dword,value] at pu
  have next := hd.same pu (gu.trans ge)
  cases eq : eat xs [34] with
  | none =>
    rw [eq] at next
    exact escapeLong next slash eq
  | some ys =>
    rw [eq] at next
    rw [eat_iff.mp eq]
    exact restart next

theorem escapeSlash (h : Run s t 0x2ad8 stop n k allow xs) :
    Outcome s stop n k allow (unescape xs) := by
  obtain ⟨a,pa,ga⟩ := at2ad8 h.toSite.start
  have ha := h.write pa ga
  obtain ⟨b,pb,gb⟩ := at2adb pa.toSite.start
  have hb := ha.write pb gb
  obtain ⟨c,pc,gc⟩ := at2ae2 pb.toSite.start
  have hc := hb.write pc gc
  obtain ⟨d,hd,value⟩ := hc.literal (Nat.lt_of_lt_of_le (by decide) h.wide) (at2ae7 pc.toSite)
    (by rw [gc,gb,ga]; exact h.regs.cur) stringImage.2.1
    (by rw [gc,gb]; rfl) (by rw [dword,gc]; rfl)
  obtain ⟨e,pe,ge,fe⟩ := at2aec hd.toSite.start
  obtain ⟨u,pu,gu⟩ := at2aee pe
  rw [fe,dword,value] at pu
  have next := hd.same pu (gu.trans ge)
  cases eq : eat xs [92] with
  | none =>
    rw [eq] at next
    exact escapeQuote next eq
  | some ys =>
    rw [eq] at next
    rw [eat_iff.mp eq]
    exact restart next

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Field
