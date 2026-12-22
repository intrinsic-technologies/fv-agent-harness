import Kernel.Proofs.EgressRunHold
import Kernel.Proofs.EgressRunVerdict
import Kernel.Proofs.HighCopyPayload

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.EgressRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

structure Call (b : PlatformState) (f : ByteArray) : Prop where
  pc : b.cpu.RIP = 0x20951e
  config : regRdi b.cpu = 0x62a9c0
  buffer : regRsi b.cpu = Tx.bufferAddr 0
  size : (regRdx b.cpu).toNat = f.size
  saved : regRbx b.cpu = regRdx b.cpu
  service : Tx.inServiceKernel pin b
  data : Staged b f

structure Filtered (cfg : FilterConfig) (f : ByteArray) (x : View) : Prop where
  pc : x.pc = 0x209523
  size : x.regs[3].toNat = f.size
  accept : x.regs[0] ≠ 0 → allowedEgressFrame cfg f = true

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ root a b c d : PlatformState} {call i k j : Nat} {s : Addr} {x : View} {f : ByteArray}

theorem call_of_staged {m : Ram} {slot : Fin 16} {va : Addr} {n : Nat}
    (src : Direct.HighCopy.Staged m b.cpu.external slot va (Tx.bufferAddr 0) n)
    (pc : b.cpu.RIP = 0x20951e) (cfg : regRdi b.cpu = 0x62a9c0)
    (buf : regRsi b.cpu = Tx.bufferAddr 0) (len : (regRdx b.cpu).toNat = n)
    (bx : regRbx b.cpu = regRdx b.cpu) (svc : Tx.inServiceKernel pin b) :
    ∃ f, Call b f ∧ ∀ i : Fin f.size,
      PageTable.userMappedByte m (va.toNat + i.val) f[i.val] slot := by
  obtain ⟨f,size,data⟩ := src.bytes
  exact ⟨f,⟨pc,cfg,buf,len.trans size.symm,bx,svc,data⟩,src.mapped size data⟩

theorem Call.interval (start : Call a f) (path : Span e sig (Holds f) call a j d)
    (whereAt : traceWith e sig b₀ call = a) (cov : CoveredPrefix e sig b₀ call) :
    ∀ t, call ≤ t → t ≤ j →
      Tx.inServiceKernel pin (traceWith e sig b₀ t) ∧
      (t < j → Tx.txDoorbellWrites (obsWith e sig b₀ t) = []) ∧
      Staged (traceWith e sig b₀ t) f := by
  have steps := (path.traced whereAt cov).2.2
  intro t afterCall beforeEnd
  have keep : Tx.inServiceKernel pin (traceWith e sig b₀ t) ∧ Staged (traceWith e sig b₀ t) f := by
    induction afterCall with
    | refl => rw [whereAt]; exact ⟨start.service,start.data⟩
    | @step k le ih =>
      have h := steps k le beforeEnd
      have old := ih (by omega)
      exact ⟨h.1 old.1,h.2.2 old.2⟩
  exact ⟨keep.1,fun lt => (steps t afterCall lt).2.1,keep.2⟩

theorem Decision.paid (run : Decision w e sig b₀ root x s i k c)
    (next : c.cpu.RIP = 0x209534) (nz : regRax c.cpu ≠ 0) :
    x.regs[0] ≠ 0 ∧ Paid (traceWith e sig b₀) i k x.regs[3].toNat := by
  unfold Decision at run
  split at run
  · obtain ⟨_,pc,_,_,p⟩ := run
    have err : (0x209534 : Addr) = 0x2095bf := next.symm.trans (p.mt.pc.trans pc)
    exact (absurd err (by decide))
  · rename_i ok
    obtain ⟨z,_,p,paid⟩ := run
    have ax : regRax c.cpu = z.regs[0] := congrArg (·[0]) p.mt.regs
    exact ⟨ok,paid (fun h => nz (ax.trans h))⟩

theorem validated (start : Call a f) (whereAt : traceWith e sig b₀ call = a)
    (cov : CoveredPrefix e sig b₀ call) (path : Span e sig (Holds f) call a j d)
    (before : call < i) (point : Point w e sig b₀ root x i b)
    (filter : Filtered (effectiveCfg pin w.deviceMac) f x)
    (run : Decision w e sig b₀ root x s i k c)
    (next : c.cpu.RIP = 0x209534) (nz : regRax c.cpu ≠ 0) (order : k ≤ j)
    (framesSame : frameCount (traceWith e sig b₀ j) = frameCount (traceWith e sig b₀ k))
    (bytesSame : byteCount (traceWith e sig b₀ j) = byteCount (traceWith e sig b₀ k)) :
    Tx.validated KernelLinkMap.pinned pin w (traceWith e sig b₀) (obsWith e sig b₀) j 0 f := by
  obtain ⟨ok,paid⟩ := run.paid next nz
  rw [filter.size] at paid
  obtain ⟨u,v,charge,hf,hb⟩ := paid.extend (Nat.le_refl i) order framesSame bytesSame
  refine ⟨filter.accept ok,call,i,u,v,before,charge,?_,?_,?_,?_,?_,?_,hf,hb,
    start.interval path whereAt cov⟩
  · rw [whereAt]; exact start.pc
  · rw [whereAt]; exact start.config
  · rw [whereAt]; exact start.buffer
  · rw [whereAt]; exact start.size
  · rw [point.actual]; exact point.mt.pc.trans filter.pc
  · rw [point.actual]
    have ax : regRax b.cpu = x.regs[0] := congrArg (·[0]) point.mt.regs
    exact fun eq => ok (ax.symm.trans eq)

end Kernel.Proofs.Direct.SlotModel.EgressRun
