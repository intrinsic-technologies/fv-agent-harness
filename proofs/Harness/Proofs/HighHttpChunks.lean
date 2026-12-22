import Harness.Proofs.HighHttpChunkHeader
import Harness.Proofs.HighHttpChunkData
import Harness.Proofs.HighHttpChunkEnd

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

variable {s t u : Slot.CPU} {n k i j num used len pos : Nat} {env : Origin}
    {bs : List Bytes} {xs ys pre line : Bytes} {c : UInt8} {b : Option UInt8} {ans : Option Bytes}

theorem chunkPayloadCert (q : FrameAt s 0x20f1) (a : ChunkTop s num pre xs k)
    (size : (gpr s 13).toNat = len) (pos : 0 < len)
    (room : pre.length+len ≤ bodyMax) (reader : Ready env s) (bound : num < 8192) :
    ∃ t bs, (∃ written, Resolution env s t bs [] pre.length written ∧
      written.Sublist (xs ++ bs.flatten) ∧
      ∀ fuel more, positiveChunk fuel pre.length len ⟨xs,bs ++ more,k⟩ = none) ∨
      ∃ part ys, Fragment env s t (if num+1 = 8192 then 0x215f else 0x20aa) bs pre.length part ∧
        ChunkTop t (num+1) (pre ++ part) ys k ∧
        (part ++ ys).Sublist (xs ++ bs.flatten) ∧ [] ∉ bs ∧
        ∀ fuel more, bodyOutput pre (positiveChunk fuel pre.length len ⟨xs,bs ++ more,k⟩) =
          bodyOutput (pre ++ part) (chunks fuel (pre ++ part).length ⟨ys,more,k⟩) := by
  obtain ⟨v,bs,res⟩ := chunkDataCert q a size pos room reader
  rcases res with ⟨written,fail,sub,eq⟩|⟨part,ys,front,cur,clean,eq⟩
  · exact ⟨v,bs,.inl ⟨written,fail,sub,fun _ _ => by rw [positiveChunk,eq]⟩⟩
  rw [List.append_nil] at cur
  have src : (part ++ ys).Sublist (xs ++ bs.flatten) := by
    have full := data_stream (eq [])
    simp only [stream,List.append_nil,List.flatten_nil] at full
    rw [full]
    exact .refl _
  obtain ⟨w,ds,r⟩ := chunkDelimiterCert front.here cur (reader.move front clean)
  rcases r with ⟨fail,short⟩|⟨zs,run,last,rest,ok,crlf⟩
  · refine ⟨w,bs ++ ds,.inl ⟨part,fail.beforeWrites front,?_,fun fuel more => ?_⟩⟩
    · have sub := stream_join (ds := ds) src (List.nil_sublist _)
      rw [List.append_nil] at sub
      exact sub
    rw [List.append_assoc,positiveChunk,eq]
    exact short more _
  have lenEq := data_length (eq [])
  have total : (pre ++ part).length = pre.length+len := by rw [List.length_append,lenEq]
  obtain ⟨t,pt,top⟩ := advanceChunkCert run.here last total bound
  refine ⟨t,bs ++ ds,.inr ⟨part,zs,(front.then run).after pt.step,top,stream_join src rest,cleanAppend clean ok,
    fun fuel more => ?_⟩⟩
  rw [List.append_assoc,positiveChunk,eq,total]
  dsimp only
  rw [crlf]
  cases chunks fuel (pre.length+len) ⟨zs,more,k⟩ with
  | none => rfl
  | some p =>
    obtain ⟨bytes,u⟩ := p
    simp [bodyOutput,complete]

theorem chunksRunCert (measure : HighLines.SizeWalk) (fuel : Nat) (q : FrameAt s 0x20aa) (a : ChunkTop s num pre xs k)
    (idx : num + (fuel+1) = 8192) (reader : Ready env s) :
    PayloadRun env s pre (fun more => chunks (fuel+1) pre.length ⟨xs,more,k⟩) xs := by
  induction fuel generalizing s num pre xs k env
  case' succ fuel ih => skip
  all_goals
    obtain ⟨v,bs,r⟩ := chunkHeaderCert measure q a reader
    rcases r with ⟨fail,eq⟩|⟨len,ys,m,front,top,size,room,sub,clean,model⟩
    · refine ⟨v,bs,[],?_,List.nil_sublist _⟩
      dsimp only
      rw [← List.append_nil bs,eq,List.append_nil]
      exact ⟨fail.emptyAt pre.length,rfl⟩
    by_cases zero : len = 0
    · rw [ite_eq_left zero] at front
      exact (zeroChunkCert front.here top (reader.move front clean)).before (front.emptyAt pre.length) sub
        (fun more => by rw [model,ite_eq_left zero])
    rw [ite_eq_right zero] at front
    obtain ⟨w,ds,payload⟩ := chunkPayloadCert front.here top size (by omega) room
      (reader.move front clean) (by omega)
    rcases payload with ⟨written,fail,src,eq⟩|⟨part,zs,run,next,rest,ok,cont⟩
    · refine ⟨w,bs ++ ds,written,?_,stream_join (part := []) sub src⟩
      dsimp only
      rw [model,ite_eq_right zero]
      rw [← List.append_nil ds,eq,List.append_nil]
      exact ⟨fail.prepend front,rfl⟩
    have path := run.prepend front
    have source : (part ++ zs).Sublist (xs ++ (bs ++ ds).flatten) :=
      stream_join (part := []) sub rest
    first
    | rw [ite_eq_left (show num+1 = 8192 by omega)] at path
      obtain ⟨t,fail⟩ := tooManyCert path
      refine ⟨t,bs ++ ds,part,?_,(List.sublist_append_left _ _).trans source⟩
      dsimp only
      rw [model,ite_eq_right zero,← List.append_nil ds,cont,List.append_nil,chunks]
      exact ⟨fail,rfl⟩
    | rw [ite_eq_right (show num+1 ≠ 8192 by omega)] at path
      have tail := ih path.here next (by omega) (reader.move path (cleanAppend clean ok))
      simp only [List.length_append] at tail
      exact tail.before path source
        (fun more => by rw [List.append_assoc,model,ite_eq_right zero,cont,List.length_append])

theorem chunkedBodyCert (measure : HighLines.SizeWalk) (q : FrameAt s 0x209f) (a : BodyStart s .chunked xs k)
    (reader : Ready env s) :
    PayloadRun env s [] (fun more => chunks 8192 0 ⟨xs,more,k⟩) xs := by
  obtain ⟨t,pt,top⟩ := chunksBeginCert q a
  obtain ⟨u,bs,written,⟨res,consumed⟩,src⟩ :=
    chunksRunCert measure 8191 pt.here top rfl (reader.localPath pt)
  exact ⟨u,bs,written,⟨Resolution.prepend (env := env) (bs := []) res pt.step,consumed⟩,src⟩

theorem chunkedWalk (measure : HighLines.SizeWalk) : ChunkedWalk := by
  intro env s k xs q start reader
  exact chunkedBodyCert measure q start reader

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
