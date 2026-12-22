import Kernel.Proofs.UserCopyBoundedString
import Kernel.Proofs.UserCopyBoundedTrap
import Kernel.Proofs.UserCopyBoundedRun

namespace Kernel.Proofs.Direct.CopyGuard
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.PageTable
open SlotModel.Bounded.HighCert (Track)
open Direct.UserCopy.Bulk (Buffers user journal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {a : PlatformState}
  {x : View} {D : Addr → Prop} {i : Fin 16} {k : Nat}

def Follows (e : PlatformEnv) (sig : SignalSchedule) (k : Nat) (a : PlatformState)
    (x : View) : Prop :=
  ∀ {n P Q}, Track (Spill x.regs[4]) (fun _ => False) (fun p _ => P p) n x Q →
    (∀ z, Q z → z.regs[4].toNat = x.regs[4].toNat + 8) → Run e sig k a P

theorem output {va len q p : Addr} {v : UInt8}
    (same : Direct.HighCert.Matches D x (view a))
    (arg : x.regs[6] = va) (sz : x.regs[1] = len) (tree : UserState.Tree x.ram i)
    (hit : Direct.HighCopy.RxLog x.ram i va q len.toNat p v) : Out a i p := by
  obtain ⟨j,lt,address,_⟩ := hit
  have tables : Frame (c6iMetalLayout.slotTables i).contains x.ram a.cpu.external := by
    refine same.direct.mem.mono ?_
    intro r hr
    have h : BootPT.area r := by
      have := UserState.slot_tables hr
      unfold BootPT.area
      omega
    grind [Direct.Inputs]
  have walk : walkUserVa a.cpu.external (c6iMetalLayout.slotPml4 i) (va.toNat+j) =
      walkUserVa x.ram (c6iMetalLayout.slotPml4 i) (va.toNat+j) :=
    tree.holds.walk_frame tables _ _ _ _
  have size : regRcx a.cpu = len := by
    change (view a).regs[1] = _
    rw [same.regs,sz]
  have dest : regRsi a.cpu = va := by
    change (view a).regs[6] = _
    rw [same.regs,arg]
  unfold Out
  rw [size,dest]
  refine ⟨j,lt,?_⟩
  unfold userByteAddress
  rw [walk]
  exact address

theorem input {len q p : Addr} (same : Direct.HighCert.Matches D x (view a))
    (arg : q = x.regs[6]) (sz : x.regs[1] = len) (dest : Target x.regs[4] q len)
    (hit : Window q.toNat len.toNat p) : In a p := by
  have regs : a.cpu.GPR = x.regs := same.regs
  change a.cpu.GPR[6].toNat ≤ p.toNat ∧ p.toNat < a.cpu.GPR[6].toNat + a.cpu.GPR[1].toNat ∧
    AllowedIn a.cpu.GPR[4] p
  rw [regs,← arg,sz]
  exact ⟨hit.1,hit.2,dest p hit.1 hit.2⟩

theorem bulk {m : Ram} {wr : Bool} {va len s ret : Addr}
    (h : SlotModel.UserCopy.Bulk.Request m wr i va len s ret x)
    (buf : len ≠ 0 → Direct.UserCopy.Access.result m wr i va len = 0 →
      ∃ q, Buffers SlotModel.HighCert.Writable (fun _ => False) wr i
        (user (!wr) x) q len s x.ram ∧
        (wr = false → q = x.regs[6] ∧ Target x.regs[4] q len))
    (same : Direct.HighCert.Matches D x (view a)) (follow : Follows e sig k a x) :
    Run e sig k a (if wr then Out a i else In a) := by
  have choose : ∃ q, ∀ (_ : len ≠ 0) (_ : Direct.UserCopy.Access.result m wr i va len = 0),
      Buffers SlotModel.HighCert.Writable (fun _ => False) wr i (user (!wr) x) q len s x.ram ∧
      (wr = false → q = x.regs[6] ∧ Target x.regs[4] q len) := by
    by_cases ok : len ≠ 0 ∧ Direct.UserCopy.Access.result m wr i va len = 0
    · obtain ⟨q,info⟩ := buf ok.1 ok.2
      exact ⟨q,fun _ _ => info⟩
    · exact ⟨0,fun ne good => (ok ⟨ne,good⟩).elim⟩
  obtain ⟨q,info⟩ := choose
  obtain ⟨n,run⟩ := SlotModel.Bounded.UserCopy.Bulk.copy m wr i va len x.regs[4]
  refine follow (run (q := q) h rfl (fun ne good => (info ne good).1) ?_) ?_
  · intro ne good p v hit
    obtain ⟨b,dest⟩ := info ne good
    cases wr with
    | true => exact output same h.start h.size b.tree hit
    | false =>
      obtain ⟨off,lt,rfl,_⟩ := hit
      exact input same (dest rfl).1 h.size (dest rfl).2 (b.kernel.window off lt)
  · intro z post
    rw [post.sp,h.sp]
    have := h.hi
    have pop : (s + 80).toNat = s.toNat + 80 := addr_sum s 80 (by omega)
    have start : (s + 72).toNat = s.toNat + 72 := addr_sum s 72 (by omega)
    rw [pop,start]

theorem Entry.site (h : Entry i x) (same : Direct.HighCert.Matches D x (view a))
    (follow : Follows e sig k a x) : Site e sig k a i := by
  cases h with
  | @bulk m wr va len s ret req buf =>
    have path := CopyGuard.bulk req buf same follow
    have pc : a.cpu.RIP = (Direct.UserCopy.Bulk.kind wr).entry := same.pc.trans req.pc
    cases wr with
    | false =>
      refine ⟨fun hit => ?_,fun _ => path⟩
      exact (show (0x205970 : Addr) ≠ lm.rxCopyEntryPc by decide) (pc.symm.trans hit) |>.elim
    | true =>
      refine ⟨fun _ => ⟨?_,path⟩,?_⟩
      · change (view a).regs[7] = _
        rw [same.regs]
        exact req.procArg
      · rw [pc]
        intro impossible
        exact (show ¬ ((0x205b90 : Addr) = lm.copyFromUserPc ∨
          (0x205b90 : Addr) = lm.copyStrFromUserPc) by decide) impossible |>.elim
  | @string s ret req dest =>
    have pc : a.cpu.RIP = 0x205db0 := same.pc.trans req.pc
    refine ⟨fun hit => ?_,fun _ => ?_⟩
    · exact (show (0x205db0 : Addr) ≠ lm.rxCopyEntryPc by decide) (pc.symm.trans hit) |>.elim
    obtain ⟨n,run⟩ := SlotModel.Bounded.UserCopy.Str.copy req
    refine follow ((run (D := fun _ => False)).extend (fun _ _ hp => .inl hp)
      (fun _ _ hit => input same rfl rfl dest hit)) ?_
    intro z post
    rw [post.sp,req.sp]
    have := req.high
    have pop : (s + 64).toNat = s.toNat + 64 := addr_sum s 64 (by omega)
    have start : (s + 56).toNat = s.toNat + 56 := addr_sum s 56 (by omega)
    rw [pop,start]

variable [Kernel.Proofs.NetworkConfig]

theorem stableMatch (ready : SlotModel.HighCert.Ready w e a)
    (same : Direct.HighCert.Matches D x (view a))
    (fr : Frame (Resume.StableByte w) x.ram a.cpu.external) :
    Direct.HighCert.Matches (fun _ => False) x (view a) :=
  ⟨same.pc,same.regs,same.flags,fr.mono fun _ hp => hp.stable ready.world (fun _ => id)⟩

theorem Entry.kernel (h : Entry i x) (handler : SlotModel.KernelHandler w e sig)
    (ready : SlotModel.HighCert.Ready w e a) (same : Direct.HighCert.Matches D x (view a))
    (fr : Frame (Resume.StableByte w) x.ram a.cpu.external) (state : SlotModel.KernelState a) :
    Site e sig k a i := by
  apply h.site same
  intro n P Q proof popped
  exact proof.run handler ready state (stableMatch ready same fr) fr
    Direct.HighCert.Policy.none trivial (fun _ _ hp => hp) popped

theorem Entry.trap (h : Entry i x) (handler : SlotModel.Trap.Handler w e sig)
    (ready : SlotModel.HighCert.Ready w e a) (same : Direct.HighCert.Matches D x (view a))
    (fr : Frame (Resume.StableByte w) x.ram a.cpu.external) (seg : SlotModel.Trap.Segments a) :
    Site e sig k a i := by
  apply h.site same
  intro n P Q proof popped
  exact proof.runTrap handler ready seg (stableMatch ready same fr) popped

end Kernel.Proofs.Direct.CopyGuard
