import Kernel.Proofs.NicExecGuard
import Kernel.Proofs.ClockExit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ColdGuard
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions NicExec
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState}

local macro "cold_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine GuardCert.issue $site rfl ?_ (fun _ => ?_) (fun _ => ?_)
   case refine_2 =>
     first | exact SafeJournal.nil
           | (direct_normalize
              guard_stores [$facts,*])
   all_goals try direct_normalize))

local macro "cold_call " site:term:max " to " dest:term:max " return " ret:term:max
    " with " sp:term:max : tactic => `(tactic|
  (refine GuardCert.call $site $dest $ret (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
   all_goals try direct_normalize
   · direct_guard [$sp]
   · simp [$sp:term]))

namespace Rng
open Kernel.Proofs.Direct.Rng

omit [Kernel.Proofs.NetworkConfig] in
private theorem prologue_guard (rs : Regs) (m : Ram) (sp : rs[4] = 0x123fff8) :
    GuardCert 11 ⟨0x208000,rs,2,m⟩ (AtLoop rs m) := by
  cold_step ip208000 with [sp]
  · direct_guard [sp]
  cold_step ip208001 with []
  cold_step ip208004 with [sp]
  · direct_guard [sp]
  cold_step ip208005 with [sp]
  · direct_guard [sp]
  cold_step ip208006 with []
  cold_step ip208009 with []
  cold_call ip20800e to 0x2067a0 return 0x208013 with sp
  cold_step ip2067a0 with [sp]
  · direct_guard [sp]
  cold_step ip2067a1 with []
  cold_step ip2067a4 with []
  cold_step ip2067a6 with []
  apply GuardCert.done
  simp only [sp]
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,⟨_,rfl⟩,rfl⟩
  · simp [xorSpec]
  · simp
  · simp
  · simp
  · simp
  · intro j hj a b c d e f
    simp [Ne.symm a,Ne.symm c,Ne.symm d,Ne.symm e,Ne.symm f]

omit [Kernel.Proofs.NetworkConfig] in
private theorem cycle_guard (rs : Regs) (m : Ram) (fl : Addr) (p : rs[7] = 0x801000)
    (i : Nat) (hi : i < 8) (o : rs[0] = offset i) :
    GuardCert 5 ⟨0x2067b0,rs,fl,m⟩ (· = iteration rs m fl i) := by
  have dest : offset i + 0x629940#64 = dst i := by
    rw [BitVec.add_comm]; exact (BitVec.ofNat_add 0x629940 (4*i)).symm
  have addr : (dst i).toNat = 0x629940 + 4*i := addr_nat (by omega)
  cold_step ip2067b0 with []
  · direct_guard [p,o,offset]
  refine GuardCert.issue ip2067b3 rfl ?_ (fun _ => ?_) (fun _ => ?_)
  all_goals direct_normalize
  · direct_guard [p,o,offset]
  · rw [o,dest]
    apply SafeJournal.store <;> unfold Separate <;> rw [addr] <;>
      simp only [BitVec.reduceToNat] <;> omega
  cold_step ip2067b9 with []
  cold_step ip2067bd with []
  refine GuardCert.jcc ip2067c1 0x2067b0 0x2067c3 (by decide +kernel)
    (by decide) (by decide) rfl ?_
  direct_normalize
  apply GuardCert.done
  have source : 0x801000 + offset i = src i := (BitVec.ofNat_add 0x801000 (4*i)).symm
  rw [o,p,incr,loop_branch _ (by omega),source,dest]
  rfl

variable {rs : Regs} {m : Ram} {seed : Seed} {x : View}

omit [Kernel.Proofs.NetworkConfig] in
private theorem loop_guard {i : Nat} (left : Nat) (le : i+left = 8) (h : Loop rs m seed i x) :
    GuardCert (5*left) x (Loop rs m seed 8) := by
  induction left generalizing i x with
  | zero =>
    have he : i = 8 := by omega
    exact .done (he ▸ h)
  | succ k ih =>
    have hi : i < 8 := by omega
    have pc : x.pc = 0x2067b0 := h.pc.trans (by simp [nextPc,Nat.ne_of_lt hi])
    have step := GuardCert.atPc pc (cycle_guard x.regs x.ram x.flags h.ptr i hi h.index)
    rw [Nat.mul_succ,Nat.add_comm]
    exact step.bind fun _ eq => ih (by omega) (eq.symm ▸ h.preserve hi)

omit [Kernel.Proofs.NetworkConfig] in
private theorem reset_guard {d : BitVec 32} {n : Nat} {Q : View → Prop}
    (site : Site 0x2067c3 (Form.storeImm 0x48 (.rip d) 0))
    (hd : 0x2067c3#64+11+d.signExtend 64 = 0x629960) (fl : Addr)
    (cont : GuardCert n ⟨0x2067ce,rs,fl,resetCounter m⟩ Q) :
    GuardCert (n+1) ⟨0x2067c3,rs,fl,m⟩ Q := by
  refine .issue site rfl ?_ (fun _ => ?_) (fun _ => ?_)
  · change Inside Workspace (0x2067c3#64+11+d.signExtend 64) 8
    rw [hd]
    direct_guard []
  · change SafeJournal (Write.store (0x2067c3#64+11+d.signExtend 64) 0#64).journal
    rw [hd]
    exact .store (by decide) (by decide)
  · change GuardCert n ⟨0x2067ce,rs,fl,memStore m (0x2067c3#64+11+d.signExtend 64) 0#64⟩ Q
    rw [hd]
    exact cont

omit [Kernel.Proofs.NetworkConfig] in
private theorem epilogue_guard (h : Loop rs (stack m rs) seed 8 x) :
    GuardCert 3 x (Post rs m seed) := by
  have sp := h.sp
  have ip : x.pc = 0x2067c3 := h.pc
  obtain ⟨bp,ret⟩ := saved_words h
  apply GuardCert.atPc ip
  refine reset_guard ip2067c3 (by decide +kernel) _ ?_
  cold_step ip2067ce with []
  · direct_guard [sp]
  cold_step ip2067cf with []
  · direct_guard [sp]
  apply GuardCert.done
  rw [sp]
  change Post rs m seed ⟨memLoad (resetCounter x.ram) 0x123ffd8 64,
    Vector.set (Vector.set (Vector.set x.regs 4 0x123ffd8)
      5 (memLoad (resetCounter x.ram) 0x123ffd0 64)) 4 0x123ffe0,x.flags,resetCounter x.ram⟩
  rw [ret,bp]
  refine ⟨rfl,?_,?_,?_,by simp,by simp,?_,?_,h.final rfl,output_bytes h,store_zero_bytes _ 0x629960,
    state_frame h⟩
  · simp; exact h.index
  · simpa [stack_dword] using h.last 7 rfl
  · simpa using h.key
  · simpa using h.ptr
  · intro j hj a b c d e f
    simp [Ne.symm d,Ne.symm e]
    exact h.rest j hj a b c d e f

theorem boot_certificate (hb : Booted pin w e b) : GuardCert 54 (view b) (Outcome e b) := by
  have start := entry hb
  have sp : b.cpu.GPR[4] = 0x123fff8 := by
    have eq := start.rsp
    rw [hb.1.1.layoutIsC6iMetal] at eq
    exact eq
  unfold view
  rw [start.rip,start.flags]
  apply GuardCert.bind (m := 43) (prologue_guard _ _ sp)
  intro y arrived
  have init := Loop.start arrived (stack_seed _ (seeded_boot hb))
  exact (loop_guard 8 rfl init).bind (m := 3) fun _ => epilogue_guard

end Rng

namespace Clock
open Kernel.Proofs.Direct.Clock

omit [Kernel.Proofs.NetworkConfig] in
private theorem prologue_guard (rs : Regs) (flags : Addr) (m : Ram) (epoch : Addr)
    (sp : rs[4] = 0x123ffe0) (arg : memLoad m 0x801020 64 = epoch) :
    GuardCert 8 ⟨0x208013,rs,flags,m⟩ (AtRead ⟨0x208013,rs,flags,m⟩ epoch) := by
  refine GuardCert.issue ip208013 rfl ?_ (fun _ => .nil) (fun _ => ?_)
  all_goals direct_wide
  · direct_guard [sp]
  cold_call ip20801b to 0x206d10 return 0x208020 with sp
  cold_step ip206d10 with [sp]
  · direct_guard [sp]
  cold_step ip206d11 with []
  cold_step ip206d14 with [sp]
  · direct_guard [sp]
  cold_step ip206d15 with [sp]
  · direct_guard [sp]
  cold_step ip206d16 with []
  cold_call ip206d19 to 0x2074f0 return 0x206d1e with sp
  apply GuardCert.done
  simp only [sp]
  refine ⟨rfl,?_,?_,?_,?_,rfl,rfl,?_⟩
  · simp
  · simp
  · simpa using arg
  · simpa using arg
  · intro j hj a b c d e f
    simp [Ne.symm c,Ne.symm d,Ne.symm e,Ne.symm f]

theorem entry {w e b x} (hb : Booted pin w e b) (r : Direct.Rng.Outcome e b x) :
    GuardCert 8 x (AtRead x e.bootEpochSec.toBitVec) := by
  have ip : x.pc = 0x208013 := r.pc
  have init : (⟨0x208013,x.regs,x.flags,x.ram⟩ : View) = x := by rw [← ip]
  exact init ▸ prologue_guard x.regs x.flags x.ram _ r.sp (epoch_read hb r)

omit [Kernel.Proofs.NetworkConfig] in
theorem rdtsc_safe (x : View) : ∀ sample, SafeJournal (ClockRead.form.eval x sample).write.journal :=
  fun _ => .nil

omit [Kernel.Proofs.NetworkConfig] in
private theorem storeClock {n : Nat} {Q : View → Prop} {x : View} {pc : Addr} {d : BitVec 32}
    {r : BitVec 3} (site : Site pc (Form.store64 0x48 r (.rip d))) (a next : Addr)
    (hd : pc+7+d.signExtend 64 = a) (hf : pc+7 = next)
    (ip : x.pc = pc) (safe : Inside Workspace a 8)
    (mac : Separate a 8 0x62a9c6 6) (flag : Separate a 8 0x62a9d8 4)
    (cont : GuardCert n ⟨next,x.regs,x.flags,memStore x.ram a (x.reg (Form.operandReg 0x48 r))⟩ Q) :
    GuardCert (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => ?_) (fun _ => ?_)
  · change Inside Workspace (x.pc+7+d.signExtend 64) 8
    rw [ip,hd]; exact safe
  · change SafeJournal (Write.store (x.pc+7+d.signExtend 64) (x.reg (Form.operandReg 0x48 r))).journal
    rw [ip,hd]
    exact .store mac flag
  · change GuardCert n ⟨x.pc+7,x.regs,x.flags,
      memStore x.ram (x.pc+7+d.signExtend 64) (x.reg (Form.operandReg 0x48 r))⟩ Q
    rw [ip,hd,hf]; exact cont

omit [Kernel.Proofs.NetworkConfig] in
theorem exit {x y : View} {epoch : Addr} (h : AtRead x epoch y) (tick : Addr) :
    GuardCert 9 ⟨0x2074f2,ClockRead.stamp y.regs tick,y.flags,y.ram⟩ (Post x epoch tick) := by
  have stack : (ClockRead.stamp y.regs tick)[4] = 0x123ffb8 := by simp [ClockRead.stamp,h.sp]
  refine GuardCert.issue ip2074f2 rfl trivial (fun _ => .nil) (fun _ => ?_)
  direct_wide
  refine GuardCert.issue ip2074f6 rfl trivial (fun _ => .nil) (fun _ => ?_)
  direct_wide
  cold_step ip2074f9 with []
  · constructor
    · direct_guard [stack]
    · direct_readback [stack,h.ram,saved]
  direct_readback [stack,h.ram,saved]
  refine storeClock ip206d1e 0x629968 0x206d25 (by decide +kernel) (by decide) rfl
    (by direct_guard []) (by decide) (by decide) ?_
  direct_wide
  refine storeClock ip206d25 0x629970 0x206d2c (by decide +kernel) (by decide) rfl
    (by direct_guard []) (by decide) (by decide) ?_
  direct_wide
  cold_step ip206d2c with []
  cold_step ip206d30 with []
  · direct_guard [stack,h.ram,saved,add_value]
  cold_step ip206d31 with []
  · direct_guard [stack,h.ram,saved,add_value]
  cold_step ip206d32 with []
  · constructor
    · direct_guard [stack,h.ram,saved,add_value]
    · direct_readback [stack,h.ram,saved,add_value]
  apply GuardCert.done
  direct_readback [stack,ClockRead.stamp,h.sp,h.ram,saved,h.temp,h.flags,
    shift_value,shiftCount,or_value,combine,add_value]
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp
  · direct_readback [saved]
  · direct_readback [saved]
  · simp
  · simp
  · simp [h.arg]
  · intro j hj a b c d e f
    simp [Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,Ne.symm e]
    exact h.rest j hj a b c d e f
  · rfl
  · direct_readback [saved]
  · direct_readback [saved]
  · unfold intact
    direct_frame [saved]

end Clock
end Kernel.Proofs.Direct.ColdGuard
