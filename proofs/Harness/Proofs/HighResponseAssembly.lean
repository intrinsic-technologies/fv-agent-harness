import Harness.Proofs.HighResponseBranches

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.JobChannel.Harness
open Transport (CertWalk SafeReturn HighResponse)

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [translation : Translate_Linear_To_Physical.Semantics σ]
    [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    [Separate σ] [StackModel σ] {s t : X86.State σ} {book : Doc.Archive}
    {raw : Bytes} {limit : Nat}

theorem output (project : HighProject) (emit : HighEmit)
    (q : Doc.Core s t 0x3784 raw.length raw.length []) (params : Doc.Params s raw)
    (reset : Cleared t.external) (c : Doc.Complete t.external raw book limit)
    (parsed : Provider.document raw = some (book.tree 1))
    (safe : SafeReturn (stackTop s)) (walk : CertWalk s t) :
    ∃ u, ReplyDone s u (Doc.output raw book limit).1 ∧
      FunctionData u.external raw (Doc.output raw book limit) ∧ CertWalk s u := by
  have p := Doc.projectStart q params reset c
  unfold Doc.output
  cases result : Projection.project (book.table limit) (Controller.owner .primeCounting).model with
  | none =>
    have path := project p (chunks := []) (by
      intro i items ok
      rw [result] at ok
      contradiction) safe walk
    rw [Projected,result] at path
    obtain ⟨u,ret,cert⟩ := path
    exact ⟨u,ret,FunctionData.empty,cert⟩
  | some pair =>
    obtain ⟨i,items⟩ := pair
    have size : fits (4*replyMax) raw.length := ⟨params.input.positive,params.input.bound⟩
    obtain ⟨values,answer,tree,lo,hi,kind⟩ := Projection.sound size parsed c.model result
    obtain ⟨data,pieces⟩ := c.spans result lo hi kind tree
    have path := project p (chunks := book.chunks raw i) (by
      intro a ys got
      rw [result] at got
      cases got
      exact data) safe walk
    rw [Projected,result] at path
    obtain ⟨v,finish,cert⟩ := path
    obtain ⟨u,ret,kept,full⟩ := emit finish safe cert
    exact ⟨u,ret,fun _ => ⟨⟨values,items⟩,i,((book.table limit).row i).next,
      book.chunks raw i,answer,rfl,rfl,pieces,kept⟩,full⟩

end

theorem responseRun (validate : HighValidate) (document : HighDoc)
    (project : HighProject) (emit : HighEmit) : RunResponse (zone := Transport.DecoderScope.zone) := by
  intro σ phys bindings translation events mem data separate stack
  intro s raw site args ro zero input len safe
  have entry := validate site args input len safe
  unfold fn candidate
  split
  next valid =>
    rw [ite_eq_left valid] at entry
    obtain ⟨t,p,walk⟩ := entry
    have params : Doc.Params s raw := ⟨p.input,ro,zero⟩
    have result := document params p safe walk
    cases parsed : Doc.plan raw with
    | none =>
      rw [parsed] at result
      obtain ⟨u,done,cert⟩ := result
      exact ⟨u,done,FunctionData.empty,cert⟩
    | some pair =>
      obtain ⟨book,limit⟩ := pair
      rw [parsed] at result
      obtain ⟨u,q,reset,c,tree,cert⟩ := result
      exact output project emit q params reset c tree safe cert
  next invalid =>
    rw [ite_eq_right invalid] at entry
    obtain ⟨u,done,_,cert⟩ := entry
    exact ⟨u,done,FunctionData.empty,cert⟩

open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem highResponse (validate : HighValidate) (document : HighDoc)
    (project : HighProject) (emit : HighEmit) : HighResponse := by
  intro s raw site args ro zero input len safe
  obtain ⟨u,done,history,path⟩ :=
    responseRun validate document project emit site args ro zero input len safe
  exact ⟨u,done,history,Transport.DecoderScope.forget path⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
