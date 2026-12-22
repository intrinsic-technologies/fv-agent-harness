import Harness.Proofs.ServiceHistoryPayload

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

section
omit [Bindings] in
theorem badHead (no : eat xs ys = none) (bs : Bytes) : eat xs (ys ++ bs) = none := by
  rw [combineEat,no]; rfl

omit [Bindings] in
theorem badRest (yes : eat xs ys = some proj) (no : eat proj bs = none) :
    eat xs (ys ++ bs) = none := by
  rw [combineEat,yes]; exact no

end

variable [StackModel σ] [Separate σ]

theorem message (h : Guarded .send code s t 0x2488) (state : History.State)
    (ro : Constants s.external) (src : Chunk t.external x xs) (ptr : gpr t 13 = x)
    (len : dword t 15 = word32 xs.length) (store : Stored s t.external i body) :
    (eat xs (Record.message body).json = none ∧ Returns .send s (close state)) ∨
    ∃ u tail, eat xs (Record.message body).json = some tail ∧ Flow s t u 0x27bc ∧
      gpr u 12 = gpr t 12 ∧ gpr u 13 = bump x (Record.message body).json.length ∧
      dword u 15 = word32 tail.length := by
  change (eat xs (messageKey ++ quoted body ++ literal "}]}") = none ∧ _) ∨ _
  rcases test2488 h state ro src ptr len with ⟨no,fail⟩ | ⟨a,rest,yes,ha,addr,n,ba⟩
  · exact .inl ⟨badHead (badHead no _) _,fail⟩
  rw [eat_iff.mp yes] at n
  obtain ⟨b,hb,v,_,_,bb⟩ := advance24ae ha.toGuarded
    (ha.chunk (src.cast (eat_iff.mp yes))) rfl addr n
  rcases quote24be hb.toGuarded state ro v ((ha.join hb).block.payload store) with
    ⟨no,fail⟩ | ⟨c,more,q,hc,v',bc,zero⟩
  · exact .inl ⟨badHead (badRest yes no) _,fail⟩
  have seen := eatJoin yes q
  rcases messageClose hc.toGuarded state ro zero v' with ⟨no,fail⟩ | ⟨d,last,e,hd,bd,p,l⟩
  · exact .inl ⟨badRest seen no,fail⟩
  rw [eat_iff.mp e] at l
  obtain ⟨f,hf,_,pos,size,bf⟩ := advance250f hd.toGuarded
    (hd.chunk ((fromView v').cast (eat_iff.mp e))) rfl p l
  obtain ⟨u,pu,gu⟩ := at251f hf.toSite.start
  have hu := ((((ha.join hb).join hc).join hd).join hf).sameRegs pu gu
  refine .inr ⟨u,last,eatJoin seen e,hu,?_,?_,?_⟩
  · rw [gu,bf,bd,bc,bb,ba]
  · change gpr u 13 = bump x (messageKey ++ quoted body ++ literal "}]}").length
    rw [gu,pos,List.length_append,List.length_append,bump_add,bump_add]
  rw [dword,gu]; exact size

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission
