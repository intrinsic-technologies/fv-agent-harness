import Harness.Proofs.WorkChmodWrapper
import Harness.Proofs.WorkChmodDigits

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.WorkChmod
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared ToolsArgs ProcessResults Harness.Spec.Headline
open _root_.JobChannel.Harness
open ToolsElf (modeGuardCode modeGuardFound octalCode octalFound goodMode modeBounds octalArithmetic)
open Controller (word natWord)

variable {s t u : CPU} {xs : Bytes}

variable {pc i md : Nat} {c : Region}

private theorem Exit.move (h : Exit s t pc) (p : ToolsTrace.Cursor c t u i)
    (sp : stackPtr u = stackPtr t) (bp : gpr u 5 = gpr t 5) : Exit s u i :=
  ⟨p.ready,p.rip,by rw [p.mem]; exact h.frame,sp.trans h.sp,bp.trans h.bp⟩

private theorem Exit.combine (h : Exit s t pc)
    (next : Changed t.external u.external (Spills t 2)) :
    Changed s.external u.external (Spills s 2) := by
  apply h.frame.trans
  unfold Spills at next
  rw [h.sp] at next
  exact next

private theorem Exit.issue (h : Exit s t pc) (trap : GuardedTrap t u md) : GuardedTrap s u md := by
  refine guardedTrap trap.ready trap.ip (h.combine trap.frame) trap.nr trap.path trap.mode ?_
  intro v ready ip frame sp
  obtain ⟨w,path,out,res⟩ := trap.guarded v ready ip frame sp
  exact ⟨w,path,⟨out.ready,out.ip,h.combine out.frame,out.sp.trans h.sp,out.bp.trans h.bp⟩,res⟩

private theorem toTrap (site : Binary.Site octalCode s 0x1f80) (mem : Loaded s.external)
    (low : 0x103ef0408 ≤ (stackPtr s).toNat)
    (high : (stackPtr s).toNat + 8 ≤ 0x103ff0000)
    (mode : (gpr s 2).toNat % 512 = md) : ∃ t, Safe s t ∧ GuardedTrap s t md := by
  obtain ⟨a,pa,ea⟩ := at1f80 site.tracked
  obtain ⟨b,pb,eb⟩ := at1f86 pa
  obtain ⟨c,pc,ec⟩ := at1f8d pb
  have stack : stackPtr c = stackPtr s := by
    change gpr c 4 = _
    rw [ec,eb,ea]; rfl
  have passed : (gpr c 2).toNat = md := by
    rw [ec,eb,ea]
    change ((dword s 2 &&& 511).setWidth 64).toNat = md
    rw [BitVec.toNat_setWidth,BitVec.toNat_and,show (511 : BitVec 32).toNat = 2^9-1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod,dword,BitVec.toNat_setWidth]
    change (gpr s 2).toNat % 2^32 % 512 % 2^64 = md
    have bound := Nat.mod_lt ((gpr s 2).toNat % 2^32) (by decide : 0 < 512)
    rw [Nat.mod_eq_of_lt (show (gpr s 2).toNat % 2^32 % 512 < 2^64 by omega),
      Nat.mod_mod_of_dvd _ (by decide : 512 ∣ 2^32),mode]
  obtain ⟨t,path,trap⟩ := wrapper pc.toSite (by rw [pc.mem]; exact mem)
    (by rw [stack]; exact low) (by rw [stack]; exact high)
    (by rw [ec]; rfl) (by rw [ec,eb]; rfl) passed
  have start : Exit s c 0x1f92 := ⟨pc.ready,pc.rip,by rw [pc.mem]; exact .refl,
    stack,by rw [ec,eb,ea]; rfl⟩
  exact ⟨t,(late pc.route).join path,start.issue trap⟩

private theorem model (xs : Bytes) :
    Workspace.mode xs =
      if ResultIO.modeLengthError xs then none else
      if valid xs then some (value xs 0) else none := rfl

theorem guardedTrace :
  ∀ {s : CPU} {f : Frame} {a : Tools.Action}, Tools.prepare f = some a → a.tool = .chmod →
    ReadyToStep s → s.RIP = pcAt 0x1e7f → Loaded s.external →
    0x103ef0408 ≤ (stackPtr s).toNat → (stackPtr s).toNat + 8 ≤ 0x103ff0000 →
    Resident s.external 0x100030210 (ToolsArgs.outputs a).value →
    ∃ t, Safe s t ∧
      match Workspace.mode a.value with
      | none => Exit s t (if ResultIO.modeLengthError a.value then 0x1eaf else 0x2009)
      | some md => GuardedTrap s t md := by
  intro s f a prepared _ ready ip mem low high data
  have decoded := (toolArgs_model_matches_prepare f).trans prepared
  obtain ⟨spec,clean,_,bound⟩ := toolArgs_value_safe decoded
  rw [spec] at bound data
  have len : a.value.length ≤ 65536 := by
    change (a.value ++ [0]).length ≤ 65536 + 1 at bound
    rw [List.length_append] at bound
    simp only [List.length_cons,List.length_nil] at bound
    omega
  obtain ⟨u,run,out,size⟩ := length ⟨ready,ip,wide,mem.code modeGuardFound⟩ mem low high
    data clean len
  have str := modeString data clean len mem low out.frame
  obtain ⟨read,byte⟩ := stringByte str
  rw [show (0x100030210 : Word) + 0 = 0x100030210 from rfl] at read byte
  have site : Binary.Site modeGuardCode u 0x1e8b :=
    ⟨out.ready,out.ip,wide,(out.frame.live mem).code modeGuardFound⟩
  obtain ⟨v,pv,sp,bp,digit⟩ := modeCheck site read
  have iff' : goodMode (gpr u 0) (memLoad u.external 0x100030210 8) ↔
      ResultIO.modeLengthError a.value = false := by
    rw [size,byte]
    exact goodLength _ len
  rw [model]
  cases err : ResultIO.modeLengthError a.value with
  | true =>
    have bad := mt iff'.mp (by rw [err]; decide)
    rw [ite_eq_right bad] at pv
    exact ⟨v,run.join (late pv.route),out.move pv sp bp⟩
  | false =>
    have ok := iff'.mpr err
    rw [ite_eq_left ok] at pv
    have after := out.move pv sp bp
    have nonempty := ok.1
    rw [size,natWord (by omega)] at nonempty
    obtain ⟨w,pw,sw,bw,acc⟩ := digits
      ⟨after.ready,after.ip,wide,(after.frame.live mem).code octalFound⟩
      (modeString data clean len mem low after.frame) ((digit ok).trans byte) nonempty
    have path := (run.join (late pv.route)).join (late pw.route)
    cases good : valid a.value with
    | false =>
      rw [good] at pw
      exact ⟨w,path,after.move pw sw bw⟩
    | true =>
      rw [good] at pw
      have before := after.move pw sw bw
      obtain ⟨t,last,trap⟩ := toTrap pw.toSite (before.frame.live mem)
        (by rw [before.sp]; exact low) (by rw [before.sp]; exact high) (acc good)
      exact ⟨t,path.join last,before.issue trap⟩

theorem checked : Checked := by
  intro s f a prepared tool ready ip mem low high data
  obtain ⟨t,p,h⟩ := guardedTrace prepared tool ready ip mem low high data
  refine ⟨t,Safe.route p,?_⟩
  cases mode : Workspace.mode a.value with
  | none => rw [mode] at h; exact h
  | some md => rw [mode] at h; exact GuardedTrap.toTrap h

end JobChannel.HTTPS.Agent.WorkChmod
