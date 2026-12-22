import Kernel.Proofs.IngressRunLeaf
import Kernel.Proofs.HighCopyIngressNetRxRouteShadow
import Kernel.Proofs.EgressRunPacket

namespace Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Direct.IngressFilter (LoadAt Source fetch_key)
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem Kernel.Proofs.Direct.SlotModel.LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev Run (w : InitialWorld) :=
  StackOnly.RxRoute.HighCert.Checked w Payload (fun _ _ => False) False

variable {w : InitialWorld} {x : View} {f : ByteArray} {n : Nat}
  {Q : View → Prop} {pc p : Addr} {op : Form} {am : AddrMode}
  {len bits : Nat} {dst : BitVec 5} {code : List UInt8}

theorem atPc (ip : x.pc = pc) (path : Run w n ⟨pc,x.regs,x.flags,x.ram⟩ Q) : Run w n x Q := by
  rw [← ip] at path
  exact path

theorem readOnly (site : HighCert.Site Payload pc op)
    (skip : StackOnly.RxRoute.Stamp False pc op) (pub : Direct.HighCert.Public w op)
    (ip : x.pc = pc) (guard : op.guard x) (quiet : ∀ q, (op.eval x q).write = .none)
    (next : ∀ q, Run w n ((op.eval x q).apply x) Q) : Run w (n+1) x Q := by
  have clean (q : Sample) (a : Addr) (v : UInt8) : (a,v) ∉ (op.eval x q).write.journal := by
    rw [quiet]
    exact List.not_mem_nil
  exact .step skip (.memory site (fun q a v hit _ => clean q a v hit))
    (pub.atView site.stable) ip guard (fun q a v hit _ => clean q a v hit) next

theorem loadAt (load : LoadAt pc code len bits dst am) (skip : pc ≠ 0x205b90 ∧ pc ≠ 0x202310)
    (ip : x.pc = pc) (src : Source Payload x.ram p (bits/8)) (ea : x.ea am len = p)
    (cont : Run w n ⟨pc + bump len,x.put dst ((memLoad x.ram p bits).setWidth 64),x.flags,x.ram⟩ Q) :
    Run w (n+1) x Q := by
  refine readOnly (load.site src) ⟨skip.1,skip.2,rfl⟩ (fetch_key _ _ _ _ _ _) ip
    ⟨ea,src.low.bounds,src.low.present⟩ (fun _ => rfl) fun _ => ?_
  rw [← ip] at cont
  exact cont

theorem step8 (h : Packet x.ram f) (load : LoadAt pc code len 8 dst am)
    (skip : pc ≠ 0x205b90 ∧ pc ≠ 0x202310) (ip : x.pc = pc) (i : Nat)
    (hi : i < f.size) (ea : x.ea am len = buf + bump i)
    (cont : Run w n ⟨pc + bump len,x.put dst ((PacketFilter.byteAt f i).toBitVec.setWidth 64),
      x.flags,x.ram⟩ Q) : Run w (n+1) x Q := by
  apply loadAt load skip ip (h.source.sub i 1 hi) ea
  rw [h.load hi]
  exact cont

theorem step16 (h : Packet x.ram f) (load : LoadAt pc code len 16 dst am)
    (skip : pc ≠ 0x205b90 ∧ pc ≠ 0x202310) (ip : x.pc = pc) (i : Nat)
    (hi : i + 2 ≤ f.size) (ea : x.ea am len = buf + bump i)
    (cont : Run w n ⟨pc + bump len,x.put dst ((memLoad x.ram (buf + bump i) 16).setWidth 64),
      x.flags,x.ram⟩ Q) : Run w (n+1) x Q :=
  loadAt load skip ip (h.source.sub i 2 hi) ea cont

end Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
