import Harness.Proofs.ProcessCoreCommand
import Harness.Proofs.ProcessCoreResultPipe

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ProcessCore
open Harness.Spec.Runtime JobChannel.Startup JobChannel.Controller JobChannel.Controller.Dispatch
open JobChannel.Controller.Writing JobChannel.Controller.Parsing
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open scoped JobChannel.Controller.Slot2
open Core (CPU)

variable {P : Prop} {r : KernelRun} {k n count turn idx : Nat} {ed : Edition}
  {s origin : CPU} {q : Ports} {d : Bytes} {keys : List Bytes} {cfg : Harness.Config}
  {items : List Harness.Item}

theorem Missing.batch (h : Missing r k n P s q) (run : Replay r k n ed P)
    (p : Progress (Built.image ed) ed cfg origin s keys count turn idx d items)
    (f : Program (Built.image ed) ed) (text : utfCode.found (Built.image ed)) :
    ∃ (records : List Harness.Record) (t : CPU) (q' : Ports), items = records.map Harness.Record.item ∧
      Progress (Built.image ed) ed cfg origin t keys count turn count
        (d ++ records.flatMap Harness.Record.json) [] ∧ Missing r k n P t q' := by
  induction items generalizing s q idx d with
  | nil =>
    have size := p.size
    rw [List.length_nil,Nat.add_zero] at size
    subst idx
    refine ⟨[],s,q,rfl,?_,h⟩
    rw [List.flatMap_nil,List.append_nil]
    exact p
  | cons item items ih =>
    cases item with
    | message b =>
      obtain ⟨t,go,next⟩ := p.message f.writers
      obtain ⟨rs,w,last,order,post,more⟩ := ih (h.travel run go) next
      refine ⟨.message b :: rs,w,last,?_,?_,more⟩
      · rw [List.map_cons,← order]; rfl
      · rw [List.flatMap_cons,← List.append_assoc]; exact post
    | call c =>
      obtain ⟨_,_,row⟩ := p.first
      obtain ⟨_,_,start,reads⟩ := h.issue run p.atItem f p.context.saved p.index row
      obtain ⟨frame,_,_,good,back,point,cur,args⟩ := reads.resultPipe run start f text p.context.saved c
      obtain ⟨u,go,next⟩ := Progress.append (record := .call c frame) p f.writers good
        point cur.memory cur.index args
      obtain ⟨rs,w,last,order,post,more⟩ := ih (back.travel run go) next
      refine ⟨.call c frame :: rs,w,last,?_,?_,more⟩
      · rw [List.map_cons,← order]; rfl
      · rw [List.flatMap_cons,← List.append_assoc]; exact post

end JobChannel.HTTPS.Agent.ProcessCore
