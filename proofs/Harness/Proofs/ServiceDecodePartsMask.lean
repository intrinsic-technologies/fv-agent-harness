import Harness.Proofs.ServiceDecodePartsUnpack
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
variable {seen : List Bytes} {opt : Option Bytes} {v : Nat}

variable {items : List Item} {item : Item} {num : Nat}

namespace Parts
variable {mode : Bool} {obj addr : Nat} {f : Fields.Index} {expected : Bytes}
variable {tab : Table}

def Result (s t ancestor : X86.State σ) : Option (List Item) → Prop
  | none => Returned s t ancestor 0
  | some items => Returned s t ancestor 1 ∧ Batch ancestor t.external items

def Reject (s ancestor : X86.State σ) := ∃ t, Returned s t ancestor 0

def allowed (mode : Bool) (f : Fields.Index) :=
  f.bits ≠ 0 ∧ f.bits &&& forbidden mode = 0

instance (mode : Bool) (f : Fields.Index) : Decidable (allowed mode f) := by
  unfold allowed; infer_instance

structure Checked (s t ancestor : X86.State σ) (pc obj i : Nat) (mode : Bool) (items : List Item)
    (f : Fields.Index) : Prop extends Active s t ancestor pc obj i mode items where
  fields : Fields.Grid t.external (fieldsAt s) f

theorem Checked.later (p : Checked s t ancestor pc obj i mode items f) (q : Cursor partsCode t u j)
    (sp : gpr u 4 = gpr t 4) (keep : Kept t u) : Checked s u ancestor j obj i mode items f :=
  ⟨p.toActive.later q sp keep,q.mem.symm ▸ p.fields⟩

theorem Checked.resume (p : Checked s t ancestor pc obj i mode items f)
    (q : At s u ancestor j) (keep : Kept t u)
    (diff : Changed t.external u.external (nested s)) : Checked s u ancestor j obj i mode items f :=
  ⟨p.toActive.resume q keep diff (by unfold nested middle; intros; omega),p.args.gridMove p.fields diff⟩

variable [Separate σ] [StackModel σ]

theorem reject (p : At s t ancestor 0x48a1) : Reject s ancestor := by
  obtain ⟨a,ha,ga⟩ := x48a1 p.site.start
  rw [BitVec.xor_self] at ga
  have pa := p.later ha (by rw [ga]; rfl) (by rw [ga]; rfl)
  obtain ⟨u,pu,_⟩ := finish (val := 0) pa (by rw [dword,ga]; rfl)
  exact ⟨u,pu⟩

theorem maskTest (p : Active s t ancestor 0x47da obj i mode items)
    (eq : dword t 0 = f.bits) (grid : Fields.Grid t.external (fieldsAt s) f) :
    if allowed mode f then ∃ u, Checked s u ancestor 0x47eb obj i mode items f
    else Reject s ancestor := by
  obtain ⟨a,ha,ga,fa⟩ := x47da p.site.start
  obtain ⟨b,hb,gb⟩ := x47dc ha
  rw [fa,eq] at hb
  have pb := p.later hb (by rw [gb,ga]) (by
    intro r hr
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rw [gb,ga])
  by_cases z : f.bits = 0
  · rw [z,beq_self_eq_true] at pb
    rw [ite_eq_right (fun h => h.1 z)]
    exact reject pb.toAt
  rw [beq_eq_false_iff_ne.mpr z] at pb
  obtain ⟨c,hc,gc,fc⟩ := x47e2 pb.site.start (pb.read32 44 (by decide))
  obtain ⟨u,hu,gu⟩ := x47e5 hc
  have val : dword b 0 = f.bits := by rw [dword,gb,ga]; exact eq
  rw [fc,val,pb.frame 44,pb.masks] at hu
  have pu := pb.later hu (by rw [gu,gc]; rfl) (by
    intro r hr
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gu,gc]; rfl))
  split
  · next ok =>
    rw [beq_iff_eq.mpr ok.2] at pu
    refine ⟨u,pu,?_⟩
    rw [hu.mem,hb.mem]; exact grid
  · next bad =>
    rw [beq_eq_false_iff_ne.mpr (fun e => bad ⟨z,e⟩)] at pu
    exact reject pu.toAt

theorem checkFields (p : Active s t ancestor 0x47cb obj i mode items)
    (h : Contains s.external tab) (pos : 0 < i) (lt : i < tab.limit) :
    match tab.fields i with
    | none => Reject s ancestor
    | some f => if allowed mode f then ∃ u, Checked s u ancestor 0x47eb obj i mode items f
      else Reject s ancestor := by
  obtain ⟨a,pa,eq,grid⟩ := unpackPart p h pos lt
  cases table : tab.fields i with
  | some f =>
    rw [table,presence] at eq
    exact maskTest pa eq (grid f table)
  | none =>
    rw [table,presence] at eq
    obtain ⟨b,hb,gb,fb⟩ := x47da pa.site.start
    obtain ⟨c,hc,gc⟩ := x47dc hb
    rw [fb,eq,beq_self_eq_true] at hc
    have pc := pa.toAt.later hc (by rw [gc,gb]) (by rw [gc,gb])
    exact reject pc

end Parts
end JobChannel.HTTPS.Agent.ServiceElf.Decode
