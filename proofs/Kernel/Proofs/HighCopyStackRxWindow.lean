import Kernel.Proofs.HighCopyStackRxFrame
import Kernel.Proofs.HighCopyStackGuard

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Checked.Ena Kernel.Spec.PageTable
open Direct.HighCopy (packet_at dma_stable)
open Direct.RunService (source Held Packet Reading Active History rxLog_away rxLog_ctrl)
open Kernel.Proofs.Direct.UserCopy.Bulk (Buffers)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {pkt : RxCompletion} {va cap : Addr} {x y : View} {m : Ram} {P : History}
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {base b : PlatformState}
variable {h k : Nat} {live : List RxCompletion}

omit [Kernel.Proofs.NetworkConfig] in
theorem rxFit (pkt : RxCompletion) (cap : Addr) : (rxCount pkt cap).toNat ≤ pkt.len :=
  by rw [rxCount_nat]; exact Nat.min_le_left _ _

omit [Kernel.Proofs.NetworkConfig] in
theorem rxHeld (packet : Packet P m pkt) {p : Addr} (inside : RxWindow pkt cap p) : Held pkt p := by
  unfold RxWindow Window at inside
  rw [packet.address,rxCount_nat] at inside
  have := packet.fits
  refine .inr ⟨packet.small,?_⟩
  change RunService.bufBase pkt.id ≤ p.toNat ∧ p.toNat < RunService.bufBase pkt.id + 2048
  omega

theorem rxPolicy (packet : Packet P m pkt) :
    Direct.HighCert.Policy e sig
      (SlotModel.HighCert.Trace (RxWindow pkt cap) (RxJournal pkt va cap m) w e sig)
      (RxWindow pkt cap)
      (fun i c => Reading e sig base h pkt live i c ∧ Frame (Held pkt) m c.cpu.external) := by
  rintro i a c o ⟨inv,keep⟩ trace
  have footprint : ∀ p, Direct.HighCert.Held (RxWindow pkt cap) p →
      DmaRun.InputByte p ∨ ∃ d ∈ pkt :: live, Held d p :=
    fun _ hit => .inr ⟨pkt,List.mem_cons_self,rxHeld packet hit.2⟩
  obtain ⟨post,frame⟩ := Active.slot_policy rxLog_away rxLog_ctrl footprint inv trace
  have held := (inv.edge trace.edge (.slotTrace trace rxLog_away rxLog_ctrl)).2 pkt List.mem_cons_self
  exact ⟨⟨post,keep.trans held⟩,frame⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem RxEntry.window (entry : RxEntry pkt va cap x y) (packet : Packet P x.ram pkt) :
    Frame (RxWindow pkt cap) x.ram y.ram := by
  refine entry.frame.mono ?_
  intro p hp
  have lo : 0x1610000 ≤ (source pkt).toNat := packet.range.1
  unfold RxWindow Window at hp
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem RxEntry.buffers (entry : RxEntry pkt va cap (view b) y)
    (active : Reading e sig base h pkt live k b)
    (tree : UserState.Tree b.cpu.external 0) (back : UserRun.SlotBacked b.cpu.external 0) :
    Buffers SlotModel.HighCert.Writable (RxWindow pkt cap) true 0 y.regs[2]
      (source pkt) (rxCount pkt cap) 0x123fe80 y.ram := by
  have packet := packet_at active
  have orig := Buffers.receive active tree back entry.request.lo entry.request.hi (rxFit pkt cap)
  rw [entry.src]
  refine ⟨tree.frame entry.request.frame,?_,orig.kernel.frame (entry.window packet),
    dma_stable orig.spill.2.1,orig.spill,orig.apart,orig.fixed⟩
  intro p hp
  rw [entry.frame p (by have := UserState.slot_high hp; unfold Window; omega)]
  exact back _ hp

omit [Kernel.Proofs.NetworkConfig] in
theorem RxEntry.access (entry : RxEntry pkt va cap x y) (tree : UserState.Tree x.ram 0)
    {i : Nat} {p : Addr} (hp : userByteAddress y.ram 0 (va.toNat+i) true p) :
    userByteAddress x.ram 0 (va.toNat+i) true p := by
  have tables : Frame (c6iMetalLayout.slotTables 0).contains x.ram y.ram := by
    refine entry.frame.mono ?_
    intro q hq
    have := UserState.slot_tables hq
    unfold Window
    omega
  have walk : walkUserVa y.ram (c6iMetalLayout.slotPml4 0) (va.toNat+i) =
      walkUserVa x.ram (c6iMetalLayout.slotPml4 0) (va.toNat+i) :=
    tree.holds.walk_frame tables _ _ _ _
  unfold userByteAddress at hp ⊢
  rw [walk] at hp
  exact hp

omit [Kernel.Proofs.NetworkConfig] in
theorem RxEntry.log (entry : RxEntry pkt va cap x y) (tree : UserState.Tree x.ram 0)
    (packet : Packet P x.ram pkt) {p : Addr} {v : UInt8}
    (log : RxJournal pkt va cap y.ram p v) : RxJournal pkt va cap x.ram p v := by
  obtain ⟨i,hi,hp,read⟩ := log
  have atByte : RxWindow pkt cap (source pkt + bump i) :=
    ⟨(packet.read.window i (Nat.lt_of_lt_of_le hi (rxFit pkt cap))).1,by
      have := packet.read.hi
      have := rxFit pkt cap
      unfold bump
      rw [addr_sum _ _ (by omega)]
      omega⟩
  exact ⟨i,hi,entry.access tree hp,(entry.window packet _ atByte).symm.trans read⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem rxCopy (hw : valid w) (active : Reading e sig base h pkt live k b)
    (tree : UserState.Tree b.cpu.external 0) (back : UserRun.SlotBacked b.cpu.external 0)
    (va cap : Addr) :
    ∃ n, ∀ {y}, RxEntry pkt va cap (view b) y →
      Guarded w (RxWindow pkt cap) (RxJournal pkt va cap b.cpu.external) n y
        (RxResult pkt va cap y) := by
  obtain ⟨n,run⟩ := guarded_copy hw b.cpu.external true 0 va (rxCount pkt cap)
  have packet := packet_at active
  have hi : (source pkt).toNat + pkt.len ≤ 0x1620000 := packet.range.2.2
  have fit := rxFit pkt cap
  refine ⟨n,?_⟩
  intro y entry
  exact run (UserCopy.Bulk.Request.ofSlot entry.request)
    (fun _ _ => entry.buffers active tree back)
    (fun _ _ => .low hw (by omega)) (fun _ _ => .rx hw)
    (fun _ _ _ _ log => entry.log tree packet log)

end Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
