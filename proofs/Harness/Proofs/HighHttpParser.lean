import Harness.Proofs.HighHttpHeaders
import Harness.Proofs.HighHttpFraming

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t u : Slot.CPU} {n k i j : Nat} {h : Fields} {xs ys : Bytes} {env : Origin}
    {bs : List Bytes} {f g : HeaderParser} {m : Mode}

theorem payload (counted : CountedWalk) (chunked : ChunkedWalk) (q : FrameAt s (bodyStart m)) (a : BodyStart s m xs k)
    (reader : Ready env s) : PayloadRun env s [] (fun more => entity m ⟨xs,more,k⟩) xs := by
  cases m with
  | counted n => exact counted q a reader
  | chunked => exact chunked q a reader

theorem afterHeadersCert (counted : CountedWalk) (chunked : ChunkedWalk)
    (r : HeaderExitCert env s (fun blocks => readHead ⟨[],blocks,0⟩))
    (reader : Ready env s) : ∃ t bs written, Resolution env s t bs (Http.response bs) 0 written ∧
      written.Sublist bs.flatten ∧ AllBlocksUsed bs := by
  obtain ⟨v,bs,out⟩ := r
  rcases out with ⟨fail,eq⟩|⟨h,ys,m,front,blank,clean,model⟩
  all_goals first | dsimp only at eq | dsimp only at model
  · have rejected := eq []
    rw [List.append_nil] at rejected
    exact ⟨v,bs,[],by rw [Http.response,rejected]; exact fail,List.nil_sublist _,
      by intro mode mid raw last h; rw [rejected] at h; contradiction⟩
  obtain ⟨w,decision⟩ := framingCert (env.more bs) front.here blank
  rcases decision with ⟨fail,eq⟩|⟨mode,path,start,ok⟩
  · have rejected := (model []).trans (eq [])
    rw [List.append_nil] at rejected
    have done := fail.prepend front
    rw [List.append_nil] at done
    exact ⟨w,bs,[],by rw [Http.response,rejected]; exact done,List.nil_sublist _,
      by intro mode mid raw last h; rw [rejected] at h; contradiction⟩
  obtain ⟨t,ds,written,⟨result,consumed⟩,sub⟩ := payload counted chunked path.here start
    ((reader.move front clean).localPath path)
  have done := result.prepend (front.after path.step)
  have source := (model []).trans (ok [])
  rw [List.append_nil] at source
  have used : AllBlocksUsed (bs ++ ds) := by
    intro kind mid raw last head body
    rw [(model ds).trans (ok ds)] at head
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj head)
    dsimp only at consumed
    rw [body] at consumed
    exact consumed
  refine ⟨t,bs ++ ds,written,?_,?_,used⟩
  case refine_2 =>
    rw [List.flatten_append]
    exact sub.trans ((head_stream source).append_right _)
  rw [Http.response,(model ds).trans (ok ds)]
  dsimp only at done ⊢
  cases e : entity mode ⟨ys,ds,m⟩ with
  | none => rw [e] at done; exact done
  | some p =>
    obtain ⟨raw,last⟩ := p
    rw [e] at done
    exact done

theorem executionOfParts (status : StatusWalk) (fields : FieldWalk) (counted : CountedWalk)
    (chunked : ChunkedWalk) : Execution := by
  intro d s first p stack
  let env : Origin := ⟨d,[]⟩
  have h := p.point
  have frame : Saved s 0x1bda 6 [pcAt 0x1bd6] :=
    ⟨h.mapped,h.wide,h.ready,h.rip,h.bank.free.fewer (by decide),h.bank.used⟩
  obtain ⟨a,walk,r⟩ := enterFrame frame h.high
  have reader := entered (env := env) p walk r first (by simp [env]) stack
  obtain ⟨q,delta⟩ := r.frameAt p
  have access := p.parser.move (show PostDelta s a (stackPtr s).toNat from
    ⟨delta.change,delta.keep,delta.fixed⟩)
  have head : HeaderExitCert env a (fun blocks => readHead ⟨[],blocks,0⟩) := by
    obtain ⟨t,bs,failed|⟨xs,k,ok⟩⟩ := statusStartCert status q
      ((r.args 7 (by decide)).trans p.output) access reader
    · exact ⟨t,bs,.inl failed⟩
    exact acceptedHeadersCert fields ok reader
  obtain ⟨t,bs,written,result,_,used⟩ := afterHeadersCert counted chunked head reader
  obtain ⟨u,progress,res⟩ := result.finish p r
  refine ⟨u,bs,?_,res,used⟩
  simpa only [Present,Origin.more,env,List.append_nil] using progress reader.atSite

theorem parserOfParts (status : StatusWalk) (fields : FieldWalk) (counted : CountedWalk)
    (chunked : ChunkedWalk) : Parser :=
  (executionOfParts status fields counted chunked).parser

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
