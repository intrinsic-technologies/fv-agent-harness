import Kernel.Proofs.ProcessPathSemanticsQuery
import Kernel.Proofs.ProcessFilesReplay

namespace Kernel.Proofs.Direct.ProcessPath
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.PageTable Kernel.Spec.Guarantees.ProcessView.Files
open SlotModel.FsRun.Resolve
open Direct.UserCopy.Str (Prefix Nonzero)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {x y z : View} {s : Addr} {i : Fin 16} {a orig : PlatformState}
    {j l va : Nat} {raw : List UInt8} {path : Path}

private theorem addressUnique {m : Ram} {w w' : Bool} {p q : Addr}
    (h : userByteAddress m i va w p) (h' : userByteAddress m i va w' q) : p = q := by
  unfold userByteAddress at h h'
  split at h
  · rename_i base writable eq
    rw [eq] at h'
    exact h.2.2.2.2.trans h'.2.2.2.2.symm
  · rename_i base writable eq
    rw [eq] at h'
    exact h.2.2.2.trans h'.2.2.2.symm
  · contradiction

private theorem copyByte (call : Called (view a) s z) (st : Stack s)
    (tree : UserState.Tree (view a).ram i)
    (pre : Prefix i (s+16) z (j+1) y.ram)
    (src : ProcessView.BytesAt a i (view a).regs[6].toNat (raw ++ [0]))
    (lt : l < j+1) (bound : l < (raw ++ [0]).length) :
    Direct.UserCopy.Str.byte i z l = (raw ++ [0])[l] := by
  obtain ⟨w,p,addr,rp⟩ := src l bound
  obtain ⟨copied,rd,_⟩ := pre.bytes l lt
  have hi := st.hi
  have fr := call.frame st
  have tables : Frame (c6iMetalLayout.slotTables i).contains (view a).ram z.ram :=
    fr.mono fun _ hp => by have := UserState.slot_tables hp; unfold Window; omega
  have walk : walkUserVa z.ram (c6iMetalLayout.slotPml4 i) ((view a).regs[6].toNat+l) =
      walkUserVa (view a).ram (c6iMetalLayout.slotPml4 i) ((view a).regs[6].toNat+l) :=
    tree.holds.walk_frame tables _ _ _ _
  rw [call.path] at copied
  unfold userByteAddress at copied
  rw [walk] at copied
  have same := addressUnique (w' := true) (q := Direct.UserCopy.Str.pa i z l) addr copied
  have far := UserState.slot_high (userByteAddress_in_slot addr)
  have bytes := fr p (by unfold Window; omega)
  rw [← same] at rd
  exact Option.some.inj (rd.symm.trans (bytes.trans rp))

theorem copyRaw (call : Called (view a) s z) (st : Stack s)
    (tree : UserState.Tree (view a).ram i)
    (pre : Prefix i (s+16) z (j+1) y.ram)
    (nz : Nonzero i z j) (zero : Direct.UserCopy.Str.byte i z j = 0)
    (src : ProcessView.BytesAt a i (view a).regs[6].toNat (raw ++ [0])) (clean : 0 ∉ raw) :
    raw.length = j ∧ Raw y.ram (view a).regs[2] raw := by
  have same := fun l (lt : l < j+1) (le : l ≤ raw.length) =>
    copyByte call st tree pre src lt (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
  have size : raw.length = j := by
    rcases Nat.lt_trichotomy raw.length j with lt | eq | gt
    · have last := same raw.length (by omega) (Nat.le_refl _)
      rw [List.getElem_append_right (Nat.le_refl _),List.getElem_singleton] at last
      exact (nz _ lt last).elim
    · exact eq
    · have early := same j (by omega) (by omega)
      rw [List.getElem_append_left gt,zero] at early
      exact (clean (early.symm ▸ List.getElem_mem (l := raw) gt)).elim
  refine ⟨size,clean,?_⟩
  intro t ht
  have val := same t (by omega) (by omega)
  rw [List.getElem_append_left ht] at val
  have copy := (pre.bytes t (by omega)).2.2
  rw [call.buf,val] at copy
  exact PrepParams.byte_load copy

def ExactCopy (a : PlatformState) (i : Fin 16) (y : View) : Prop :=
  ∀ {j : Nat}, y.regs[0] = bump j → j < 256 → ∀ {raw : List UInt8}, 0 ∉ raw →
    ProcessView.BytesAt a i (view a).regs[6].toNat (raw ++ [0]) →
    raw.length = j ∧ Raw y.ram (view a).regs[2] raw

theorem exactCopy (call : Called (view a) s z) (st : Stack s)
    (tree : UserState.Tree (view a).ram i)
    (post : Direct.UserCopy.Str.Post i (s+16) 0x203f41 z y) : ExactCopy a i y := by
  intro j ax small raw clean src
  obtain ⟨n,pre,outcome⟩ := post.result
  generalize val : y.regs[0] = v at outcome
  rw [val] at ax
  have low : v.toNat = j := by rw [ax,bump,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  cases outcome with
  | full => change 0xffffffffffffffea = j at low; omega
  | miss => change 0xfffffffffffffff2 = j at low; omega
  | nul index lt nz zero =>
    rw [call.count] at lt
    change index < 256 at lt
    rw [bump,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at low
    subst index
    exact copyRaw call st tree pre nz zero src clean

theorem Source.query (h : Source orig a i va) (addr : (view a).regs[6].toNat = va)
    (links : Links orig.cpu.external) (bytes : ExactCopy a i y)
    (ax : y.regs[0] = bump j) (small : j < 256) (arg : PathAt orig i va path) :
    ∃ raw, Query (view a) y i j orig.cpu.external raw path := by
  obtain ⟨raw,ne,_,clean,src,base⟩ := arg
  have data := h.bytes _ src
  rw [← addr] at data
  obtain ⟨len,copy⟩ := bytes ax small clean data
  refine ⟨raw,links,h.meta,copy,len,?_⟩
  cases raw with
  | nil => exact (ne rfl).elim
  | cons b tail =>
    have first : memLoad y.ram (view a).regs[2] 8 = b.toBitVec := by
      have head := copy.bytes 0 (by simp)
      rw [bump,BitVec.add_zero] at head
      exact head
    by_cases slash : b = 47
    · have absolute : (b :: tail).head? = some 47 := congrArg some slash
      rw [ite_eq_left absolute] at base
      exact ⟨[],0,.root,by rw [start,startAt,first,slash,ite_eq_left (by decide)]; rfl,base⟩
    have relative : (b :: tail).head? ≠ some 47 := fun eq => slash (Option.some.inj eq)
    rw [ite_eq_right relative] at base
    obtain ⟨prefixPath,u,look,cwdVal,eq⟩ := base
    have ns : b.toBitVec ≠ 0x2f := fun he => slash (UInt8.toBitVec_inj.mp he)
    refine ⟨prefixPath,u,look,?_,eq⟩
    rw [start,startAt,first,ite_eq_right ns]
    change u.val = (SlotModel.FsRun.Resolve.cwd a.cpu.external i).toNat
    rw [← h.cwd,SlotModel.FsRun.Resolve.cwd,PrepMap.load32 _ (by rw [cwd_addr]; omega)]
    exact cwdVal.symm

end Kernel.Proofs.Direct.ProcessPath

namespace Kernel.Proofs.Direct.ProcessPath
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Transport
open SlotModel SlotModel.FsRun SlotModel.FsRun.Resolve
open Kernel.Proofs.Direct.FsRun (lm)
open ProcessFiles.Ordinary (Cost)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {a : PlatformState} {k : Nat} {s ret : Addr} {i : Fin 16}

variable [Kernel.Proofs.NetworkConfig]

theorem copyBody {z : View} (call : Called (view a) s z) (st : Stack s)
    (target : memLoad (view a).ram (s+184) 64 = ret)
    (caller : (view a).regs[7] = proc lm i) (buf : Buffer (view a).regs[2])
    (inputs : FamilyFiles.ResolveInputs w e i a) :
    ∃ n, FileCopy w n z (fun y => Copied (view a) s ret y ∧ ExactCopy a i y) := by
  have c := call.args st caller buf inputs.layout inputs.tree inputs.back
  have off : ∀ l, l < z.regs[1].toNat → ¬ StackCopy.PhysKeep (z.regs[6] + bump l) := by
    intro l hl
    rw [call.count] at hl
    rw [call.buf]
    exact pathOff buf l hl
  obtain ⟨n,_,run⟩ := StackCopy.UserCopy.Str.copyFile (P := fun _ => True)
    (w := w) (C := True) (K := StackCopy.PhysKeep) (D := fun _ => False) (J := fun _ _ => False)
    c (fun _ => inputs.slot) (fun _ h hs => StackCopy.PhysKeep.stack_off hs h) off
  exact ⟨n,run.weaken fun _ post =>
    ⟨call.copied st buf target post,exactCopy call st inputs.tree post⟩⟩

theorem copyPlan (handler : KernelHandler w e sig) (inputs : FamilyFiles.ResolveInputs w e i a)
    (seg : KernelState a) (pc : (view a).pc = 0x203f10) (sp : (view a).regs[4] = s+184)
    (st : Stack s) (target : memLoad (view a).ram (s+184) 64 = ret)
    (caller : (view a).regs[7] = proc lm i) (buf : Buffer (view a).regs[2]) :
    ∃ m, Cost e sig (CopyTickS w e sig) (17+m) k a
      (fun _ => HighCert.KernelResult (fun _ => False) w e a
        (fun y => Copied (view a) s ret y ∧ ExactCopy a i y)) := by
  apply CopyGuard.Caller.bindVariable (copyFollowBefore (k := k) handler inputs.ready seg
    (.refl _) (.refl _) (entryBefore pc sp st))
  rintro j b ⟨rd,ks,keep,data,z,called,same,stable⟩
  obtain ⟨l,run⟩ := copyBody called st target caller buf inputs
  refine ⟨l,CopyGuard.Caller.PlanCost.weaken
    (copyFollowBefore (k := j) handler rd ks same stable run) ?_⟩
  rintro _ _ ⟨rd',ks',keep',data',post⟩
  exact ⟨rd',ks',keep.trans keep',data.trans data',post⟩

end Kernel.Proofs.Direct.ProcessPath
