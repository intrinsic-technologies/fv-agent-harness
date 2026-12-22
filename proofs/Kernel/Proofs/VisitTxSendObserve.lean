import Kernel.Proofs.VisitTxSendHead
import Kernel.Proofs.SysCallTxCompleteStrongCq

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Phase
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.NetRun.TxComplete (At phaseAm phase_ea phase_dma saved ip209610)
open Direct.SlotModel.NetRun.TxComplete.Leaf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k i j p : Nat} {z : View}

def Seen (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (p k : Nat)
    (b : PlatformState) (j : Nat) (c : PlatformState) : Prop :=
  ∃ i a, Span e sig (Cq.TxTick w e sig) k b i a ∧
    memLoad a.cpu.external (Direct.EgressRun.cqPtr p + 3) 8 &&& 1 ≠ BitVec.ofNat 8 (p / 256 % 2) ∧
    Span e sig (Cq.TxTick w e sig) i a j c

theorem Seen.extend (seen : Seen w e sig p k b i a)
    (post : Span e sig (Cq.TxTick w e sig) i a j c) : Seen w e sig p k b j c := by
  obtain ⟨t,d,pre,hit,last⟩ := seen
  exact ⟨t,d,pre,hit,last.trans post⟩

theorem Seen.before (seen : Seen w e sig p i a j c)
    (pre : Span e sig (Cq.TxTick w e sig) k b i a) : Seen w e sig p k b j c := by
  obtain ⟨t,d,rest,hit,last⟩ := seen
  exact ⟨t,d,pre.trans rest,hit,last⟩

theorem sample (handler : KernelHandler w e sig) (inv : At w e z 0x209610 b) :
    Resume.PlanCost e sig (Cq.TxTick w e sig) 1 k b (fun j c =>
      HighCert.Ready w e c ∧ KernelState c ∧ ∃ i a o,
      Span e sig (Cq.TxTick w e sig) k b i a ∧
      Direct.HighCert.Matches (fun _ => False) (view b) (view a) ∧
      NetRun.Sampled w e sig 0x209610
        (NetRun.test8X ((view b).ea phaseAm 6) 0x43 phaseAm 1) i a c o ∧
      Span e sig (Cq.TxTick w e sig) i a j c) := by
  have site := ip209610 ((view b).ea phaseAm 6)
  refine Live.single (G := Resume.Eligible sig)
    (I := fun i a => Span e sig (Cq.TxTick w e sig) k b i a ∧ HighCert.Ready w e a ∧
      KernelState a ∧ Direct.HighCert.Matches (fun _ => False) (view b) (view a))
    ⟨.zero _ _,inv.ready,inv.state,.refl _⟩ ?_ ?_
  · rintro i a _ _ ⟨path,rd,st,mt⟩ blocked
    have raised := rd.raise (sig i)
    have clear : ¬ Resume.Pending (raiseSignal (sig i) a) :=
      fun pending => blocked ⟨pending,raised.free,raised.run.movss⟩
    have ip : a.cpu.RIP = 0x209610 := mt.pc.trans inv.ip
    obtain ⟨c,o,s⟩ := NetRun.sample site rd clear ip
      (NetRun.probe_guard rd.aperture (phase_dma inv.r15 inv.r12) (phase_ea mt.regs)) (fun _ => rfl)
    obtain ⟨next,_,dk,cs,ss,carry⟩ := s.after
    have state : KernelState c := ⟨by rw [cs]; exact st.cs,by rw [ss]; exact st.ss,dk.segments st.data⟩
    have tick : Cq.TxTick w e sig i a c o := .inr (.inr
      ⟨_,_,s,by decide,by decide,fun _ => rfl,st.segments,
        _,_,_,_,_,_,Cq.cqPhase inv.r15 inv.r12,.inl rfl⟩)
    exact ⟨c,o,s.edge,tick,⟨next,state,i,a,o,path,mt,s,(Span.zero _ _).snoc s.edge tick⟩,carry⟩
  · rintro i a _ _ ⟨path,rd,st,mt⟩ go
    have ip : a.cpu.RIP = 0x209610 := mt.pc.trans inv.ip
    have text : inText a.cpu.RIP := ip.symm ▸ site.bytes.1
    obtain ⟨d,c,o,r,irq⟩ := handler rd.toReady st.segments text go
    obtain ⟨next,_,res⟩ := (HighCert.phase irq).resume rd st.segments
    have en : Cq.TxTick w e sig i a d o := .inr (.inl
      ⟨⟨.enter rd st.segments (HighCert.phase irq),.enter irq⟩,
        by unfold Registry.PC.skip; rw [ip]; decide,by rw [ip]; decide,⟨fun _ => text,rd.masked⟩⟩)
    have lv : Cq.TxTick w e sig (i+1) d c r := .inr (.inl
      ⟨⟨.leave rd st.segments (HighCert.phase irq),.leave irq⟩,
        by unfold Registry.PC.skip; rw [irq.trip.delivery.rip]; decide,
        by rw [irq.trip.delivery.rip]; decide,NanoTime.Sys.pauseLeaveControl irq⟩)
    exact ⟨_,c,irq.trip.detour en lv,
      ⟨(path.snoc irq.trip.enter en).snoc irq.trip.leave lv,next,irq.kernel st,mt.trans res⟩,
      irq.consumes⟩

theorem branch (handler : KernelHandler w e sig) (inv : At w e z 0x209610 b)
    (head : Head p z.ram) :
    Resume.PlanCost e sig (Cq.TxTick w e sig) 6 k b (fun j c =>
      (At w e z 0x209627 c ∨ At w e z 0x209644 c ∧ Seen w e sig p k b j c) ∧
      (view c).regs[13] = (view b).regs[13]) := by
  refine (sample handler inv).bind (m := 5) ?_
  rintro i d ⟨rd,st,t,u,o,pre,mt,s,last⟩
  have regs : (view d).regs = (view b).regs := s.result.regs.trans mt.regs
  have pc : (view d).pc = 0x209616 := by
    rw [s.result.pc]
    change (view u).pc + bump 6 = _
    have old : (view b).pc = 0x209610 := inv.ip
    rw [mt.pc,old]
    decide
  have fr : Frame Direct.Inputs b.cpu.external d.cpu.external :=
    mt.direct.mem.trans (s.frame.mono fun _ hp => Direct.Inputs.stable rd.world hp)
  refine (Cq.seg handler rd st (NetRun.TxComplete.Leaf.decidedA pc)).history.weaken ?_
  rintro j c ⟨after,_,rc,kc,_,_,y,⟨ypc,ykeep,yram⟩,my⟩
  have keep (l : Nat) (hl : l < 32) (n0 : l ≠ 0) (n1 : l ≠ 1) :
      (view c).regs[l] = (view b).regs[l] := by
    rw [my.regs,ykeep l hl n0 n1,regs]
  have final : Frame Direct.Inputs d.cpu.external c.cpu.external := by
    change Frame _ (view d).ram (view c).ram
    rw [← yram]
    exact my.mem
  have mk (addr : Addr) (ip : c.cpu.RIP = addr) : At w e z addr c :=
    ⟨rc,kc,ip,(keep 4 (by decide) (by decide) (by decide)).trans inv.sp,
      (keep 5 (by decide) (by decide) (by decide)).trans inv.bp,
      (keep 3 (by decide) (by decide) (by decide)).trans inv.bx,
      (keep 12 (by decide) (by decide) (by decide)).trans inv.r12,
      (keep 15 (by decide) (by decide) (by decide)).trans inv.r15,
      inv.frame.trans ((fr.trans final).mono fun _ hp => hp.1)⟩
  refine ⟨?_,keep 13 (by decide) (by decide) (by decide)⟩
  have ip : c.cpu.RIP = y.pc := my.pc
  rw [ypc] at ip
  split at ip
  · exact .inl (mk _ ip)
  · rename_i ne
    exact .inr ⟨mk _ ip,t,u,pre,hit inv head fr s ne,last.trans after⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Phase
