import Kernel.Proofs.ProcessRunContext
import Kernel.Proofs.ProcessRunPublish

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.ProcessRun Kernel.Proofs.KernelObjects.Proc
open Direct.FsRecovery (Bounded descriptor_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

slot_rule ProcessRun.ip201591
slot_rule ProcessRun.ip201597
slot_rule ProcessRun.ip20159f
slot_rule ProcessRun.ip2015ac
slot_rule ProcessRun.ip2015af
slot_rule ProcessRun.ip2015b2

theorem ip2015a6 : Site 0x2015a6 (FsRecovery.Fork.incMem32 (.base 0 (.d32 0x222b00))) :=
  ⟨FsRecovery.Fork.incMem32_ok _ (by unfold AddrMode.Valid; decide) rfl rfl,
    FsRecovery.Fork.incMem32_local _,by decide +kernel,by intro s t; rfl⟩

variable {p c : Fin 16} {m n : Ram} {rs : Regs} {x y : View} {pid : BitVec 32}

def cwd (m : Ram) (p : Fin 16) := memLoad m (fieldAddr p 724) 32

def cwdRam (m : Ram) (p c : Fin 16) :=
  let t := memStore m (fieldAddr c 724) (cwd m p)
  let a := inodeRefs (cwd m p)
  memStore (memStore t a (memLoad t a 32 + 1)) 0x123fee8 0x2015b7#64

theorem cwd_area (v : BitVec 32) (small : v.toNat < 256) : Inside Workspace (inodeRefs v) 4 := by
  unfold Inside
  rw [inodeRefs_toNat small]
  exact ⟨by omega,by omega,fun _ _ _ => .inl ⟨by omega,by omega⟩⟩

theorem cwd_words (c : Fin 16) (small : (cwd m p).toNat < 256) :
    cwd (cwdRam m p c) c = cwd m p ∧
    memLoad (cwdRam m p c) (inodeRefs (cwd m p)) 32 = memLoad m (inodeRefs (cwd m p)) 32 + 1 := by
  have base := field_nat c (off := 724) (by decide)
  have ref := inodeRefs_toNat small
  constructor
  · change memLoad (cwdRam m p c) (fieldAddr c 724) 32 = _
    unfold cwdRam
    rw [read_past _ _ _ _ _ ?_,read_past _ _ _ _ _ ?_,read_back _ _ _ (by decide) (by decide)]
    all_goals unfold Separate; (try simp only [BitVec.reduceToNat]); omega
  · unfold cwdRam
    rw [read_past _ _ _ _ _ ?_,read_back _ _ _ (by decide) (by decide),read_past _ _ _ _ _ ?_]
    all_goals unfold Separate; (try simp only [BitVec.reduceToNat]); omega

def outsideCwd (c : Fin 16) (q : Addr) :=
  ¬ Window (0x20d210 + 912*c.val + 724) 4 q ∧
  ¬ Window 0x222ae0 (8296*256) q ∧ ¬ Window 0x123fee8 8 q

theorem cwd_frame (c : Fin 16) (small : (cwd m p).toNat < 256) :
    Frame (outsideCwd c) m (cwdRam m p c) := by
  have base := field_nat c (off := 724) (by decide)
  have ref := inodeRefs_toNat small
  unfold cwdRam
  refine Frame.afterWrite _ _ _
    (Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_)
      (by omega) ?_) (by decide) ?_
  all_goals
    intro q h lo hi
    unfold outsideCwd Window at h
    try simp only [BitVec.reduceToNat] at lo hi
    omega

theorem descriptors_stable (f : Frame (Window (0x20d210 + 912*p.val + 776) 128) m n)
    (h : Bounded m p) : Bounded n p := by
  intro d
  have same : Direct.FsRecovery.entry n p d = Direct.FsRecovery.entry m p d := by
    apply f.load
    unfold Inside Window
    rw [descriptor_nat]
    exact ⟨by omega,by omega,fun _ _ _ => by constructor <;> omega⟩
  rw [same]
  exact h d

structure AtFiles (rs : Regs) (p c : Fin 16) (x y : View) : Prop where
  pc : y.pc = 0x208620
  sp : y.regs[4] = 0x123fee8
  bp : y.regs[5] = x.regs[5]
  src : y.regs[6] = entryAddr p
  dst : y.regs[7] = entryAddr c
  idx : y.regs[12] = forkOff c.val
  r13 : y.regs[13] = rs[13]
  ram : y.ram = cwdRam x.ram p c
  ret : memLoad y.ram 0x123fee8 64 = 0x2015b7

theorem fork_to_files (pc : x.pc = 0x201591) (sp : x.regs[4] = 0x123fef0)
    (a : ForkLocals rs p c x.regs) (small : (cwd x.ram p).toNat < 256) :
    Cert 7 x (AtFiles rs p c x) := by
  have r724 : forkOff c.val + 0x20d4e4#64 = fieldAddr c 724 := ProcRecovery.fork_field c 724
  apply Cert.atPc pc
  slot_step ip201591 with [a.parent]
  · exact proc_input p (off := 724) (n := 4) (by decide)
  slot_step ip201597 with [a.idx,r724]
  · exact proc_write c (off := 724) (n := 4) (by decide)
  slot_step ip20159f with []
  slot_step ip2015a6 with [FsRecovery.Fork.incMem32,Direct.Form.inc_value]
  · exact cwd_area _ small
  slot_step ip2015ac with [a.child]
  slot_step ip2015af with [a.parent]
  refine Cert.call ip2015b2 0x208620 0x2015b7 (by decide +kernel) rfl (by decide) rfl ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  apply Cert.done
  refine ⟨rfl,by simp [sp],by simp,by simp,by simp,by simpa using a.idx,by simpa using a.r13,?_,?_⟩
  · rw [sp]
    rfl
  · simp [sp,word64_at]

theorem fork_directory (pc : x.pc = 0x201591) (sp : x.regs[4] = 0x123fef0)
    (a : ForkLocals rs p c x.regs) (small : (cwd x.ram p).toNat < 256)
    (diff : p ≠ c) (bound : Bounded x.ram p)
    (prepared : Prepared x.ram c pid) (saved : ForkSaved rs x.ram) :
    let t := cwdRam x.ram p c
    Cert (7 + (Direct.FsRecovery.Fork.cost t x.regs[5] p + 8)) x
      (ForkReturn rs (publishRam (Direct.FsRecovery.Fork.output t x.regs[5] p c) c)
        (pid.setWidth 64)) := by
  dsimp only
  apply Cert.bind (fork_to_files pc sp a small)
  intro y call
  have fr : Frame (outsideCwd c) x.ram y.ram := call.ram.symm ▸ cwd_frame c small
  have descriptors : Bounded y.ram p := by
    apply descriptors_stable _ bound
    refine fr.mono ?_
    intro q hq
    unfold outsideCwd Window
    unfold Window at hq
    by_cases same : p.val = c.val <;> refine ⟨?_,?_,?_⟩ <;> omega
  have roles : Frame RoleBytes x.ram y.ram := by
    refine fr.mono ?_
    rintro q ⟨i,hq⟩
    unfold outsideCwd Window
    unfold Window at hq
    by_cases same : i.val = c.val <;> refine ⟨?_,?_,?_⟩ <;> omega
  have stack : Frame (Window 0x123fef0 48) x.ram y.ram := by
    refine fr.mono ?_
    intro q hq
    unfold outsideCwd Window
    unfold Window at hq
    refine ⟨?_,?_,?_⟩ <;> omega
  have ret := fork_finish diff descriptors call.pc call.sp call.src call.dst call.ret
    call.idx call.r13 (prepared.frame roles) (saved.frame stack)
  unfold inheritedRam at ret
  rw [call.ram,call.bp] at ret
  exact ret

end Kernel.Proofs.Direct.SlotModel.ProcessRun
