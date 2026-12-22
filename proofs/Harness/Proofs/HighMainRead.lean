import Harness.Proofs.HighMainReadDispatch
import Harness.Proofs.HighMainReadStep
import Harness.Proofs.HighMainStable
import Harness.Proofs.HighMainRejectSpec
import Harness.Proofs.ProcessServiceCalls

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open AppWalk (Resting config)
open Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n t : Nat} {z : Socket} {s : Slot.CPU} {p : Code.Port}

private theorem linkedRead (history : ServiceCalls) (calls : HighSys.LinkedCalls)
    (run : Run r k t) (link : Linked r k n t (config r k) z s)
    (step : ReadStep p s) :
    Next r k n t z fun u => Stable s u ∧
      ∃ a b bs, Code.Port.Result (physicalEnv r k t) p s a b u bs := by
  obtain ⟨a,pre,req,_,post⟩ := step
  have sim : Simulates r k t := fun {_ _} edge =>
    run.horizon.simulates run.view run.forms edge
  rcases link.walk run.horizon sim pre.walk with done | ⟨i,le,site⟩
  · exact .inl done
  obtain ⟨ed,pin⟩ := run.pin
  have prior := history pin run.horizon run.first run.view run.tls run.forms run.dispatch
    run.sends (Nat.le_add_right _ _) site.bound site.user
  rcases calls run.horizon run.first run.view prior site req with
    done | ⟨j,b,bs,lt,back,_,ret⟩
  · exact .inl done
  obtain ⟨u,after,stable,result⟩ := post ret.trap
  rcases back.walk run.horizon sim after.walk with done | ⟨m,later,last⟩
  · exact .inl done
  exact .inr ⟨m,u,by omega,last,stable,a,b,bs,result⟩

private theorem readLoop (history : ServiceCalls) (calls : HighSys.LinkedCalls)
    (run : Run r k t) (read : p.fd = 0) (I : Slot.CPU → Prop)
    (step : ∀ {v ys}, I v → Code.Prefix p v ys → ReadStep p v)
    (safe : ∀ {v}, I v → p.Safe v)
    (keep : ∀ {v a b u bs}, I v →
      Code.Port.Result (physicalEnv r k t) p v a b u bs →
      p.used v < (p.limit v).toNat → I u)
    (stop : ∀ {v a b u ys bs j}, I v → Code.Prefix p v ys →
      Code.Port.Result (physicalEnv r k t) p v a b u bs → bs.length = 0 →
      Linked r k j t (config r k) z u → WireFromTls r t)
    {xs : Bytes} (link : Linked r k n t (config r k) z s) (rest : Resting r k z s)
    (inv : I s) (buf : Code.Prefix p s xs) :
    Next r k n t z fun u => Resting r k z u ∧ I u ∧ At u p.done ∧
      (p = .requestData → gpr u 13 = 1) ∧
      ∃ ys : Bytes, ys.length = (p.limit u).toNat ∧ Resident u.external (p.base u) ys := by
  suffices ∀ fuel : Nat, (p.limit s).toNat - xs.length ≤ fuel →
      Next r k n t z fun u => Resting r k z u ∧ I u ∧ At u p.done ∧
        (p = .requestData → gpr u 13 = 1) ∧
        ∃ ys : Bytes, ys.length = (p.limit u).toNat ∧ Resident u.external (p.base u) ys from
    this _ (Nat.le_refl _)
  intro fuel
  induction fuel generalizing n s xs with
  | zero =>
    intro bound
    have lt := buf.small
    rw [buf.index] at bound
    omega
  | succ fuel ih =>
    intro bound
    rcases linkedRead history calls run link (step inv buf) with
      done | ⟨m,u,later,back,stable,a,b,bs,result⟩
    · exact .inl done
    by_cases empty : bs.length = 0
    · exact .inl (stop inv buf result empty back)
    have next := keep inv result buf.small
    by_cases more : (xs ++ bs).length < (p.limit s).toNat
    · have fewer : (p.limit u).toNat - (xs ++ bs).length ≤ fuel := by
        rw [result.limit,List.length_append]
        omega
      have advanced := buf.more result empty read (safe inv) more
      rcases ih back (stable.rest rest) next advanced fewer with
        done | ⟨l,v,lt,last,out⟩
      · exact .inl done
      exact .inr ⟨l,v,Nat.lt_trans later lt,last,out⟩
    obtain ⟨here,size,data⟩ := buf.done result empty read (safe inv) more
    exact .inr ⟨m,u,later,back,stable.rest rest,next,here,result.status,xs ++ bs,
      by rw [result.limit]; exact size,data⟩

theorem readOfGuest (head : ReadHeader) (body : ReadBody)
    (dispatch : ReadDispatch) (stopped : ReadStopped)
    (history : ServiceCalls) (calls : HighSys.LinkedCalls)
    (cleanup : Cleanup) (invalid : Invalid) : Read := by
  intro r k n t z root s loop run link rest hdr buf
  have sim : Simulates r k t := fun {_ _} edge =>
    run.horizon.simulates run.view run.forms edge
  let H := fun v => Code.Header root v (Main.bootKey r k) loop
  have halt : ∀ {v a b u ys bs j}, H v → Code.Prefix .requestHead v ys →
      Code.Port.Result (physicalEnv r k t) .requestHead v a b u bs → bs.length = 0 →
      Linked r k j t (config r k) z u → WireFromTls r t := by
    intro v a b u ys bs j h chunk result empty back
    obtain ⟨w,path,exit⟩ := stopped h chunk result empty
    rcases back.walk run.horizon sim path.walk with done | ⟨_,_,last⟩
    · exact done
    exact cleanup run last exit
  rcases readLoop history calls run (p := .requestHead) rfl H
      (fun h pre => head h pre) (fun h => h.ctx.base.readSafe)
      (fun h res lt => h.read res lt) halt link rest hdr buf with
    done | ⟨i,v,later,filled,idle,h,here,_,xs,size,data⟩
  · exact .inl done
  obtain ⟨w,path,stable,parsed⟩ := dispatch h here size data
  rcases filled.walk run.horizon sim path with done | ⟨j,le,ready⟩
  · exact .inl done
  cases eq : Main.parseHeader xs with
  | none =>
    rw [eq] at parsed
    exact .inl (invalid run ready parsed.1 parsed.2)
  | some len =>
    rw [eq] at parsed
    let B := fun v => Code.Body root v (Main.bootKey r k) loop len
    rcases readLoop history calls run (p := .requestData) rfl B
        (fun h pre => body h pre) (fun h => h.safe) (fun h res lt => h.read res lt)
        (fun h pre res empty back => cleanup run back
          ((h.read res pre.small).ctx.cleanup (res.error empty).1 (n := 1) (res.status rfl)))
        ready (stable.rest idle) parsed.1 parsed.2 with
      done | ⟨m,u,lt,last,resting,full,pc,status,ys,length,bytes⟩
    · exact .inl done
    have size' := length.trans full.len
    exact .inr ⟨m,u,by omega,last,resting,ys,by rw [size']; exact full,pc,bytes,status rfl⟩

theorem read (frame : Frame) (move : HighSys.Move) (request : PortRequest)
    (history : ServiceCalls) (calls : HighSys.LinkedCalls)
    (cleanup : Cleanup) (invalid : Invalid) : Read :=
  readOfGuest (readHeaderStep move request) (readBodyStep move request)
    (readDispatch frame) readStopped history calls cleanup invalid

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
