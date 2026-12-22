import Harness.Proofs.ControllerTransferTrace
import Harness.Proofs.Virtual.Respond
import Harness.Proofs.Broker.SlotPatch

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ProcessCore
open X86 X86.Machine X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Controller JobChannel.CoreTransfer JobChannel.Gate
open JobChannel.Broker.Linked.Binary _root_.JobChannel.Harness
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Core (CPU)
variable {s t origin : CPU} {d : Pipe} {v a : BitVec 64} {xs pre b : Bytes}

structure Receipt (d : Pipe) (s : CPU) (v : BitVec 64) (xs : Bytes) : Prop where
  result : (xs = [] ∧ v.toInt ≤ 0) ∨
    (xs ≠ [] ∧ v.toNat = xs.length ∧ xs.length ≤ (gpr s 2).toNat)
  write : xs ≠ [] → d.writes = true →
    (gpr s 2).toNat = xs.length ∧ Resident s.external (gpr s 6) xs

theorem request_size (req : Request origin d a s pre b) :
    (gpr s 2).toNat ≤ 4096 ∧ (gpr s 2).toNat ≤ b.length := by
  have bound := (count_bounds req.trap.live).2
  rw [req.trap.amount,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact bound

theorem Receipt.length (rc : Receipt d s v xs) (req : Request origin d a s pre b) :
    xs.length = copied s v ∧ xs.length ≤ (gpr s 2).toNat := by
  unfold copied
  rcases rc.result with ⟨rfl,neg⟩ | ⟨ne,num,le⟩
  · rw [List.length_nil,ite_eq_right (fun h => Int.not_lt_of_ge neg h.1)]
    exact ⟨rfl,Nat.zero_le _⟩
  · have := (request_size req).1
    have pos := List.length_pos_iff.mpr ne
    have signed : v.toInt = (xs.length : Int) := by
      rw [BitVec.toInt_eq_toNat_cond,num,ite_eq_left (by omega)]
    rw [signed,Int.toNat_natCast,ite_eq_left ⟨by omega,le⟩]
    exact ⟨rfl,le⟩

theorem Receipt.response (rc : Receipt d s v xs) (req : Request origin d a s pre b)
    (sp : Window.Span Slot2.pages a.toNat (pre.length + b.length))
    (sep : d.writes = false → Virtual.Separate origin a (pre.length + b.length))
    (ip : t.RIP = CoreTransfer.pc (sysOff d + 2)) (rax : gpr t 0 = v)
    (regs : Keep s t [0,1,11]) (fx : fixedPart t = fixedPart s)
    (mem : t.external = (Virtual.returned d s v xs).external) :
    Core.Return d s t v xs := by
  obtain ⟨cap,lim⟩ := request_size req
  obtain ⟨len,le⟩ := rc.length req
  have fd : (gpr s 7).toNat = d.fd := by rw [req.trap.regs.fd]; cases d <;> rfl
  have span := Virtual.footprint (chunk := xs) req sp (Nat.le_trans le lim)
  obtain ⟨change,bytes,ready⟩ := Slot3.patch (s := s) (t := t) span mem fx req.trap.here.ready
  have resume : Resumes d s t v := by
    refine ⟨⟨ready,ip,req.trap.here.wide,?_⟩,rax,regs⟩
    intro x hx
    have old := req.trap.here.text x hx
    refine ⟨old.1,Eq.trans ?_ old.2⟩
    have frame : Window.Within Core.home (gpr s 6).toNat (Virtual.buffer d xs).length
        s.external.ram t.external.ram := by
      rw [mem]
      exact Virtual.placement Core.home s.external.ram (gpr s 6) (Virtual.buffer d xs)
    apply frame.other span
    intro i hi
    unfold Virtual.buffer at hi
    split at hi
    · contradiction
    · rename_i wr
      rw [req.trap.regs.buf,← bump_add]
      exact (sep (Bool.eq_false_iff.mpr wr)).text _ (by omega) x hx
  cases wr : d.writes with
  | true =>
    simp only [Virtual.buffer,wr,ite_true,List.length_nil,Nat.add_zero] at change
    refine .send wr ⟨resume,change.rights,fun y _ => change.other y (by omega)⟩
      ⟨len,fun ne => ?_⟩
    obtain ⟨size,src⟩ := rc.write ne wr
    exact ⟨fd,size,Nat.le_trans le cap,src⟩
  | false =>
    simp only [Virtual.buffer,wr,Bool.false_eq_true,↓reduceIte] at change bytes
    exact .take wr ⟨resume,len,bytes,change⟩ ⟨fun _ => ⟨fd,le,cap⟩⟩

theorem Receipt.pending (rc : Receipt d s v xs) (req : Request origin d a s pre b)
    (sp : Window.Span Slot2.pages a.toNat (pre.length + b.length))
    (sep : d.writes = false → Virtual.Separate origin a (pre.length + b.length)) :
    Core.Return d s (Virtual.returned d s v xs) v xs := by
  refine rc.response req sp sep rfl ?_ (Virtual.preserved_regs s d v xs) rfl rfl
  change ((Vector.set s.GPR 0 v)[0]).setWidth 64 = v
  simp

end JobChannel.HTTPS.Agent.ProcessCore
