import Harness.Proofs.ServiceDecodePartsType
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

def textValid (mode : Bool) (o : Option Bytes) : Bool :=
  match o with
  | none => false
  | some bs => decide ((mode = false ∨ bs ≠ []) ∧ bs.length ≤ 1048576)

omit [Bindings] in
theorem validLabel (mode : Bool) (o : Option Bytes) :
    ((labelValue o 1048576 (allowEmpty mode)).setWidth 32 == 0) = !textValid mode o := by
  cases o with
  | none => rfl
  | some bs =>
    cases mode <;> by_cases empty : bs = [] <;> by_cases size : bs.length ≤ 1048576 <;>
      simp [labelValue,textValid,allowEmpty,empty,size]

variable [Separate σ] [StackModel σ]

theorem checkText (p : Checked s t ancestor 0x481d obj i mode items f)
    (h : Contains s.external tab) (bounds : Fields.Below f tab.limit) :
    if textValid mode (tab.row (f.get 17)).string then
      ∃ u, Checked s u ancestor 0x4831 obj i mode items f
    else Reject s ancestor := by
  have := h.bound
  have := bounds 17
  have idx := p.args.field p.fields (k := 17) (l := 76) (by decide) (by decide)
  obtain ⟨a,ha,ga⟩ := x481d p.site.start (p.read32 76 (by decide))
  rw [p.frame 76,show memLoad _ _ 32 = _ from idx] at ga
  obtain ⟨b,hb,gb⟩ := x4820 ha
  have pb := p.later hb (by rw [gb,ga]; rfl) (by
    intro r hr
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gb,ga]; rfl))
  obtain ⟨c,hc,gc⟩ := x4825 pb.site.start (pb.read32 48 (by decide))
  rw [pb.frame 48,pb.empties] at gc
  have pc := pb.later hc (by rw [gc]; rfl) (by
    intro r hr
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gc]; rfl))
  obtain ⟨d,w⟩ := x4828 pc.site pc.pushRoom
  have callSite := pc.invoke w (Nat.lt_of_lt_of_le (by decide) p.wide)
  have arg : dword c 7 = BitVec.ofNat 32 (f.get 17) := by rw [dword,gc,gb,ga]; exact low32 _
  obtain ⟨e,back,delta⟩ := callSite.label arg (by omega) ((h.move pc.total pc.away).string _ (bounds 17))
  have cap : (dword c 6).toNat = 1048576 := by rw [dword,gc,gb]; rfl
  have flag : dword c 2 = allowEmpty mode := by rw [dword,gc]; exact low32 _
  rw [cap,flag] at back
  have := pc.spNat
  have := p.args.depth
  have ch := delta.widen (Q := nested s) (by unfold Spills nested; intros; omega)
  have pe := pc.resume (pc.toAt.afterNested back ch) back.saved ch
  obtain ⟨r,hr,gr,fr⟩ := x482d pe.site.start
  obtain ⟨u,hu,gu⟩ := x482f hr
  rw [fr,dword,back.result,validLabel] at hu
  have pu := pe.later hu (by rw [gu,gr]) (by
    intro r hr
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rw [gu,gr])
  cases eq : textValid mode (tab.row (f.get 17)).string with
  | true => rw [eq] at pu; exact ⟨u,pu⟩
  | false => rw [eq] at pu; exact reject pu.toAt

omit [StackModel σ] in
theorem chooseMode (p : Checked s t ancestor 0x4831 obj i mode items f) :
    ∃ u, Checked s u ancestor (if mode then 0x4836 else 0x4886) obj i mode items f := by
  obtain ⟨a,ha,ga,fa⟩ := x4831 p.site.start
  obtain ⟨u,hu,gu⟩ := x4834 ha
  rw [fa,p.ptr] at hu
  have pu := p.later hu (by rw [gu,ga]) (by
    intro r hr
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rw [gu,ga])
  cases mode
  · exact ⟨u,pu⟩
  · rw [ite_eq_left (show true = true from rfl),beq_eq_false_iff_ne.mpr p.args.batchNonzero] at pu
    exact ⟨u,pu⟩

end Parts
end JobChannel.HTTPS.Agent.ServiceElf.Decode
