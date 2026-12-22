import Harness.Proofs.ServiceHistoryChunk

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission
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
variable {r : Routine} {state : History.State} {v : History.State × Bytes} {pc : Nat}
open _root_.JobChannel.Harness
variable {proj body tail : Bytes}

def messageKey := literal r#",{"type":"message","role":"assistant","content":[{"type":"output_text","text":"#
def callKey := literal r#",{"type":"function_call","call_id":"#
def nameKey := literal r#","name":""#
def argsKey := literal r#"","arguments":"#
def resultKey := literal r#",{"type":"function_call_output","call_id":"#
def outputKey := literal r#","output":"#
def brace := literal "}"

omit [Bindings] in
theorem zeroTest (small : xs.length < 2^32) :
    (word32 xs.length == 0) = decide (xs.length < 1) := by
  rw [show (0 : BitVec 32) = Controller.word32 0 from rfl,sameSize small (by decide)]
  apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq,decide_eq_true_eq]; omega

variable [StackModel σ] [Separate σ]

theorem test2488 (h : Guarded .send code s t 0x2488) (state : History.State)
    (ro : Constants s.external) (v : Chunk t.external x xs)
    (ptr : gpr t 13 = x) (len : dword t 15 = word32 xs.length) :
    (eat xs messageKey = none ∧ Returns .send s (close state)) ∨
    ∃ u tail, eat xs messageKey = some tail ∧ Flow s t u 0x24ae ∧
      gpr u 13 = x ∧ dword u 15 = word32 xs.length ∧ gpr u 12 = gpr t 12 := by
  obtain ⟨b,pb,gb,fb⟩ := at2488 h.toSite.start
  obtain ⟨c,pc,gc⟩ := at248c pb
  rw [fb,len,natWord32 v.small] at pc
  have hc := (beginFlow h).step pc (by rw [gc,gb]) (by rw [gc,gb])
    (by rw [gc,gb]) (by rw [gc,gb])
  by_cases lt : xs.length < 78
  · simp only [lt,decide_true,ite_true] at hc
    exact .inl ⟨short lt,reject hc.toGuarded⟩
  simp only [lt,decide_false,Bool.false_eq_true,ite_false] at hc
  obtain ⟨e,pe,ge⟩ := at2492 hc.toSite.start
  obtain ⟨f,pf,gf⟩ := at2497 pe
  obtain ⟨g,pg,gg⟩ := at249a pf
  have hg := hc.step pg (by rw [gg,gf,ge]; rfl) (by rw [gg,gf,ge]; rfl)
    (by rw [gg,gf,ge]; rfl) (by rw [gg,gf,ge]; rfl)
  have src : gpr g 7 = x := by rw [gg,gf,ge,gc,gb]; exact ptr
  obtain ⟨i,_,call,ok⟩ := literalCall (pat := messageKey) hg.toGuarded (at24a1 hg.toSite) ro (xs := xs)
    (by rw [src,pg.mem,pc.mem]; exact v.static) recordImage.2.2.1 (by rw [gg]; rfl)
    (Nat.le_of_not_gt lt) (by rw [gg,gf,ge]; rfl)
  have hi := hg.libStep call
  obtain ⟨j,pj,gj,fj⟩ := at24a6 hi.toSite.start
  obtain ⟨u,pu,gu⟩ := at24a8 pj
  rw [fj,ok] at pu
  have hu := hi.sameRegs pu (gu.trans gj)
  by_cases eq : xs.take messageKey.length = messageKey
  case neg =>
    simp only [eq,decide_false,Bool.not_false,ite_true] at hu
    exact .inl ⟨eatNone eq,reject hu.toGuarded⟩
  simp only [eq,decide_true,Bool.not_true,Bool.false_eq_true,ite_false] at hu
  refine .inr ⟨u,_,eatSome eq,hu,?_,?_,?_⟩
  · rw [gu,gj,call.saved 13 (by decide),gg,gf,ge,gc,gb]; exact ptr
  · rw [dword,gu,gj,call.saved 15 (by decide),gg,gf,ge,gc,gb]; exact len
  · rw [gu,gj,call.saved 12 (by decide),gg,gf,ge,gc,gb]; rfl

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission
