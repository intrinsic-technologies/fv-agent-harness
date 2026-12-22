import Harness.Proofs.HighItemCall
import Harness.Proofs.HighItemOther
import Harness.Proofs.HighItemParse

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.ProjectItem
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u : X86.State σ} {m : σ} {i j k pc : Nat} {x : Word}
  {bs xs ys : Bytes}

variable {seen : List Bytes}

variable {items : List Item}

open Transport (SafeReturn CertWalk CertCursor CertStep HighStrcmp)

variable {tab : Table} {f : Fields.Index}

variable [Separate σ] [StackModel σ]

theorem dispatch (exit : HighEpilogue) (memorise : HighRemember) (cmp : HighStrcmp)
    (parts : Parts.HighParts) (label : HighLabel) (insert : HighAdd)
    (p : Parsed s t m 0x3a1d tab seen items f) (bits : dword t 13 = f.bits) :
    ItemResult s m tab (Projection.selected tab f seen items) := by
  unfold Projection.selected
  have kind := kindCall exit cmp p
  cases eq : (tab.row (f.get 9)).string with
  | none => rw [eq] at kind; exact kind
  | some bs =>
    rw [eq] at kind
    obtain ⟨r,pr,same,keep,mask⟩ := kind
    obtain ⟨b,hb,gb,fb⟩ := step3a57 (CertCursor.start (pr.site itemFound))
    obtain ⟨u,hu,gu⟩ := step3a59 hb
    rw [fb] at hu
    have pu := pr.later hu (by rw [gu,gb]) (by rw [gu,gb]) (by rw [gu,gb]) (by rw [gu,gb]) (by rw [gu,gb])
    have tag : dword u 14 = f.bits &&& 0xfffffdde := by rw [dword,gu,gb]; exact bits ▸ mask
    by_cases yes : bs = literal "function_call"
    · rw [same.mpr yes,beq_self_eq_true] at pu
      rw [ite_eq_left (congrArg some yes)]
      obtain ⟨c,hc,gc,fc⟩ := step3b26 (CertCursor.start (pu.site callFound))
      obtain ⟨d,hd,gd⟩ := step3b2d hc
      rw [fc,tag] at hd
      have pd := pu.later hd (by rw [gd,gc]) (by rw [gd,gc]) (by rw [gd,gc]) (by rw [gd,gc]) (by rw [gd,gc])
      by_cases ok : f.bits &&& 0xfffffdde = 0x1c000
      · rw [ok,beq_self_eq_true] at pd
        simp only [guard,ite_eq_left ok]
        exact call_run exit memorise cmp insert pd
      · rw [beq_eq_false_iff_ne.mpr ok] at pd
        simp only [guard,ite_eq_right ok]
        exact rejectProjection exit pd.toChecked pd.zero
    · rw [beq_eq_false_iff_ne.mpr (fun h => yes (same.mp h))] at pu
      rw [ite_eq_right (fun h => yes (Option.some.inj h)),← eq]
      exact chooseMessage exit cmp parts label pu tag (by rw [dword,gu,gb,keep]; exact bits)

theorem item_run (exit : HighEpilogue) (unpack : HighUnpack) (memorise : HighRemember) (cmp : HighStrcmp)
    (parts : Parts.HighParts) (label : HighLabel) (insert : HighAdd)
    (p : At s t 0x39b3 tab seen items) (idx : field32 t.external (frameAt s 48) i)
    (pos : 0 < i) (lt : i < tab.limit) :
    ItemResult s t.external tab (Projection.item tab i seen items) := by
  have parse := unpackItem exit unpack p idx pos lt
  unfold Projection.item
  cases fs : tab.fields i with
  | none => rw [fs] at parse; exact parse
  | some f =>
    rw [fs] at parse
    dsimp only [guard,Option.bind_eq_bind,Option.bind,Option.pure_def] at parse ⊢
    by_cases nz : f.bits ≠ 0
    case neg => rw [ite_eq_right nz] at parse ⊢; exact parse
    rw [ite_eq_left nz] at parse ⊢
    obtain ⟨b,pb,bits⟩ := parse
    have check := checkStatus exit cmp pb bits
    split at check
    · next ok =>
      rw [ite_eq_left ok]
      obtain ⟨c,pc,mc⟩ := check
      have ids := rememberItem exit memorise pc mc
      cases memo : Projection.remember tab (f.get 5) seen with
      | none => rw [memo] at ids; exact ids
      | some next =>
        rw [memo] at ids
        obtain ⟨d,pd,md⟩ := ids
        exact dispatch exit memorise cmp parts label insert pd md
    · next bad => rw [ite_eq_right bad]; exact check

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.ProjectItem

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked

theorem highItem (exit : HighEpilogue) (unpack : HighUnpack) (memorise : HighRemember)
    (cmp : Transport.HighStrcmp) (parts : Parts.HighParts) (label : HighLabel)
    (insert : HighAdd) : HighItem := by
  intro σ _ _ _ _ _ _ _ _ s t tab seen items i p idx pos lt safe cert
  exact ProjectItem.item_run exit unpack memorise cmp parts label insert (At.wrap p safe cert) idx pos lt

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
