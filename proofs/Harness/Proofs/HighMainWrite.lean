import Harness.Proofs.HighMainWriteLoop
import Harness.Proofs.HighMainWriteSetup
import Harness.Proofs.HighMainRejectSpec
import Harness.Proofs.HighMainStable
import Harness.Proofs.ServiceKeyPipes

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.Headline.Transport (Socket)
open AppWalk (Resting config)
open Http.Cpu
open History.Machine (batchPtr)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {root s a b u : Slot.CPU} {key : Option Bytes} {loop : Main.Loop}
  {batch bs : Bytes} {p : Code.Port} {env : Secure.Environment Slot.Mem}

theorem WriteBuffer.next (buf : WriteBuffer root s key loop batch)
    (port : p = .replyHead ∨ p = .replyData) (result : Code.Port.Result env p s a b u bs) :
    WriteBuffer root u key loop batch ∧ Stable s u := by
  have wr : p.fd = 1 := by rcases port with rfl | rfl <;> rfl
  have changes : p.modified = [0,1,2,6,7,11,10] := by rcases port with rfl | rfl <;> rfl
  have fixed := result.fixed
  rw [changes] at fixed
  have saved : Kept s u := fun i hi =>
    fixed _ ((show ∀ i ∈ preserved, i ∉ [0,1,2,6,7,11,10] by decide) i hi)
  have same := (result.unchanged wr).2
  exact ⟨⟨buf.output.move (buf.output.ctx.write result wr) (fixed _ (by decide)) saved
      (fun x _ => same x),
    (fixed _ (by decide)).trans buf.ptr,by rw [fixed.dword _ (by decide),buf.size],
    fun i hi => (same _).trans (buf.data i hi)⟩,fun x _ => same x⟩

theorem WriteBuffer.headerArea (buf : WriteBuffer root s key loop batch) :
    Slot.Area (Code.Port.replyHead.base s) 5 := by
  have addr : (Code.Port.replyHead.base s).toNat = (stackPtr s).toNat + 34 :=
    buf.output.ctx.base.header
  have stack := buf.output.ctx.stack
  right
  omega

theorem WriteBuffer.bodyArea (buf : WriteBuffer root s key loop batch)
    (lim : batch.length ≤ 0x100000) :
    Slot.Area (Code.Port.replyData.base s) (Code.Port.replyData.limit s).toNat := by
  change Slot.Area (gpr s 8) (dword s 9).toNat
  rw [buf.ptr,buf.size]
  left
  change 0x100000000 ≤ 0x1003666b0 ∧ 0x1003666b0 + batch.length ≤ 0x1013e9000
  omega

variable {r : KernelRun} {k n t : Nat} {z : Socket}

private theorem normalLoop (move : HighSys.Move) (request : PortRequest)
    (history : ServiceCalls) (calls : HighSys.LinkedCalls) (cleanup : Cleanup)
    (run : Run r k t) (link : Linked r k n t (config r k) z s)
    (rest : Resting r k z s) (buf : WriteBuffer root s key loop batch)
    (port : p = .replyHead ∨ p = .replyData)
    (here : At s p.top) (ready : p.ready s)
    (lt : p.used s < (p.limit s).toNat) (area : Slot.Area (p.base s) (p.limit s).toNat) :
    Next r k n t z fun u => Resting r k z u ∧ WriteBuffer root u key loop batch ∧ At u p.done := by
  have wr : p.fd = 1 := by rcases port with rfl | rfl <;> rfl
  let I := fun v => Resting r k z v ∧ WriteBuffer root v key loop batch
  have keep : ∀ {v a b u bs}, I v → Code.Port.Result (physicalEnv r k t) p v a b u bs → I u := by
    intro v a b u bs inv result
    obtain ⟨out,stable⟩ := inv.2.next port result
    exact ⟨stable.rest inv.1,out⟩
  rcases writeLoop move request history calls run link wr here ready lt area I ⟨rest,buf⟩ keep with
    done | ⟨m,u,later,next,⟨idle,out⟩,abort | complete⟩
  · exact .inl done
  · have stop : At u 0x4bd3 := by rcases port with rfl | rfl <;> exact abort
    exact .inl (cleanup run next (out.output.ctx.cleanup (n := 1) stop out.output.status))
  · exact .inr ⟨m,u,later,next,idle,out,complete⟩

theorem replyWriteOfSetup (setup : WriteSetup) (move : HighSys.Move) (request : PortRequest)
    (history : ServiceCalls) (calls : HighSys.LinkedCalls) (cleanup : Cleanup) : ReplyWrite := by
  intro r k n t z root s loop batch run link rest out here ptr size lim data nonempty
  have sim : Simulates r k t :=
    fun {_ _} edge => run.horizon.simulates run.view run.forms edge
  have buf : WriteBuffer root s (Main.bootKey r k) loop batch := ⟨out,ptr,size,data⟩
  obtain ⟨v,walk,stable,header,top,zero,_⟩ := setup.header buf here lim
  rcases link.walk run.horizon sim walk with done | ⟨i,le,first⟩
  · exact .inl done
  rcases normalLoop move request history calls cleanup run first (stable.rest rest) header
      (p := .replyHead) (.inl rfl) top True.intro (by rw [zero]; change 0 < 5; decide)
      header.headerArea with done | ⟨j,w,later,filled,idle,after,atBody⟩
  · exact .inl done
  obtain ⟨x,path,body,start⟩ := setup.body after atBody
  rcases filled.walk run.horizon sim path.walk with done | ⟨l,step,second⟩
  · exact .inl done
  have positive : Code.Port.replyData.used x < (Code.Port.replyData.limit x).toNat := by
    rw [start]
    change 0 < (dword x 9).toNat
    rw [body.size]
    exact List.length_pos_iff.mpr nonempty
  rcases normalLoop move request history calls cleanup run second ((Stable.ofMem path.mem).rest idle)
      body (p := .replyData) (.inr rfl) path.toAt body.output.cap positive (body.bodyArea lim) with
    done | ⟨m,u,last,back,final,result,atEnd⟩
  · exact .inl done
  exact .inr ⟨m,u,by omega,back,final,result.output,atEnd⟩

theorem replyWrite (frame : ProtectedFrame) (move : HighSys.Move) (request : PortRequest)
    (history : ServiceCalls) (calls : HighSys.LinkedCalls) (cleanup : Cleanup) : ReplyWrite :=
  replyWriteOfSetup (writeSetup frame) move request history calls cleanup

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
