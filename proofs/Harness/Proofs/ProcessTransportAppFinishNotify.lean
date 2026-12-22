import Harness.Proofs.ProcessTransportAppFinishDriver
import Harness.Proofs.ServiceSecurePayload

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppFinish
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n m t : Nat} {cfg : FilterConfig} {z : Socket}
    {s u v : Slot.CPU} {vs : List Word}

variable {a : Mode}

theorem Guard.join (h : Guard s u) (openAt : AppSend.BeforeClose u.RIP)
    (next : Guard u v) : Guard s v :=
  ⟨h.path.join next.path,fun final => (h.clean openAt).join (next.clean final)⟩

theorem timed (p : Point s 0x1840 6 vs) :
    ∃ u, Guard s u ∧ gpr u = gpr s ∧ u.external = s.external ∧
      (Point u 0x1863 6 vs ∨ Point u 0x1857 6 vs) := by
  obtain ⟨b,pb,hb,gb,mb⟩ := AppFinish.nowTest p
  split at pb
  · exact ⟨b,hb,gb,mb,.inl pb⟩
  obtain ⟨c,pc,hc,gc,mc⟩ := AppFinish.deadlineTest pb
  have pre := hb.join (by rw [pb.rip]; decide) hc
  split at pc
  · exact ⟨c,pre,gc.trans gb,mc.trans mb,.inl pc⟩
  obtain ⟨e,pe,he,ge,me⟩ := AppFinish.finishByTest pc
  refine ⟨e,pre.join (by rw [pc.rip]; decide) he,ge.trans (gc.trans gb),me.trans (mc.trans mb),?_⟩
  split at pe
  · exact .inl pe
  · exact .inr pe

theorem Driver.timedAlert (d : Driver a cfg) (link : a.visit n z s)
    (live : a.active n z s) (p : Point s 0x1840 6 vs)
    (addr : a.frame s) (bank : FinishBank vs) :
    a.cut ∨ ∃ m y u, n < m ∧ a.visit m y u ∧ Point u 0x1863 6 vs ∧ Saved s u ∧
      CloseWait u cfg y := by
  obtain ⟨b,h,g,mem,whereAt⟩ := timed p
  have save := Saved.read g mem
  rcases whereAt with pb | pb
  · rcases d.ordinary link h.path (by rw [p.rip,pb.rip]; decide) with cut | ⟨m,lt,last⟩
    · exact .inl cut
    exact .inr ⟨m,z,b,lt,last,pb,save,(d.wait live).same mem⟩
  rcases d.running link h.path (h.clean (by rw [pb.rip]; decide)) (by rw [p.rip]; decide)
      (sameMemory mem) (by rw [p.rip,pb.rip]; decide) with cut | ⟨i,lt,_,next⟩
  · exact .inl cut
  obtain ⟨u,v,entry⟩ := AppFinish.notify pb
  rcases d.alert (next live) pb entry (a.move addr save.sp) bank with cut | ⟨m,y,w,later,last,wait,result⟩
  · exact .inl cut
  obtain ⟨pw,saved,_⟩ := entry.resume result (by decide)
  exact .inr ⟨m,y,w,Nat.lt_trans lt later,last,pw,save.join saved,wait⟩

theorem Driver.maybeAlert (d : Driver a cfg) (link : a.visit n z s)
    (p : Point s 0x1832 6 vs)
    (verified : memLoad s.external verifiedAddr 8 = 1 → memLoad s.external connectedAddr 8 = 1)
    (online : memLoad s.external connectedAddr 8 = 1 → a.active n z s)
    (addr : a.frame s) (bank : FinishBank vs) :
    a.cut ∨ ∃ m y u, n < m ∧ a.visit m y u ∧ Point u 0x1863 6 vs ∧ Saved s u ∧
      (memLoad u.external connectedAddr 8 = 1 → CloseWait u cfg y) := by
  obtain ⟨b,pb,h,g,mem⟩ := AppFinish.verifiedTest p
  have save := Saved.read g mem
  split at pb
  · rcases d.ordinary link h.path (by rw [p.rip,pb.rip]; decide) with cut | ⟨m,lt,last⟩
    · exact .inl cut
    refine .inr ⟨m,z,b,lt,last,pb,save,fun conn => ?_⟩
    rw [mem] at conn
    exact (d.wait (online conn)).same mem
  rename_i yes
  have one : memLoad s.external verifiedAddr 8 = 1 := by simpa using yes
  rcases d.running link h.path (h.clean (by rw [pb.rip]; decide)) (by rw [p.rip]; decide)
      (sameMemory mem) (by rw [p.rip,pb.rip]; decide) with cut | ⟨i,li,_,next⟩
  · exact .inl cut
  rcases d.clock (next (online (verified one))) pb (a.move addr save.sp) with cut | ⟨j,c,lj,linkC,live,pc,sc⟩
  · exact .inl cut
  rcases d.timedAlert linkC live pc (a.move addr (sc.sp.trans save.sp)) bank with cut | ⟨m,y,u,lm,last,pu,su,wait⟩
  · exact .inl cut
  exact .inr ⟨m,y,u,by omega,last,pu,save.join (sc.join su),fun _ => wait⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppFinish
