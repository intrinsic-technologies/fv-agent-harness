import Kernel.Proofs.FamilyPathsResolveTyped
import Kernel.Proofs.FamilyPathsStringRxCheck
import Kernel.Proofs.AssemblyLeafResolve
import Kernel.Proofs.SlotPhysTrack

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open StackCopy (PhysKeep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {k j : Nat} {o : StepObs} {s ret : Addr} {i : Fin 16}
  {x y : View} {p : Addr}

abbrev CopyTrackX (w : InitialWorld) :=
  HighCert.ATrackX w True PhysKeep (fun _ => False) (fun _ _ => False)

abbrev WalkTickX := Kernel.Proofs.Direct.NetRun.DenialVisit.Leaf Registry.PC.Journal.kept

omit [Kernel.Proofs.NetworkConfig] in
theorem physOff (lo : 0x222ae0 ≤ p.toNat) (hi : p.toNat < 0x629968 ∨ 0x62a9e2 ≤ p.toNat) :
    ¬ PhysKeep p := by
  intro h
  rcases h.region with (t|cl) | r | r
  · have := t.region
    omega
  · unfold StackCopy.ClockBytes Window at cl
    omega
  all_goals omega

omit [Kernel.Proofs.NetworkConfig] in
theorem pathOff {u : Addr} (buf : Buffer u) (l : Nat) (hl : l < 256) :
    ¬ PhysKeep (u + bump l) := by
  obtain ⟨lo,hi⟩ := buf
  have h : (u + bump l).toNat = u.toNat+l := addr_sum _ l (by omega)
  exact physOff (by omega) (.inl (by omega))

theorem physPause (pause : HighCert.KernelPauseStep w e sig k a b o) :
    HighCert.StoresAvoid PhysKeep e sig k a := by
  intro q v mem
  have h := pause.high.stores q v mem
  rw [InterruptFrame.inside] at h
  exact physOff (by omega) (.inr (by omega))

omit [Kernel.Proofs.NetworkConfig] in
theorem copyEntryX (pc : x.pc = 0x203f10) (sp : x.regs[4] = s+184) (st : Stack s) :
    CopyTrackX w 17 x (Called x s) :=
  StackCopy.UserCopy.Str.entryTameX pc sp st fun _ h hs => PhysKeep.stack_off hs h

omit [Kernel.Proofs.NetworkConfig] in
theorem copyBodyX (call : Called x s y) (st : Stack s) (target : memLoad x.ram (s+184) 64 = ret)
    (caller : x.regs[7] = proc lm i) (buf : Buffer x.regs[2])
    (layout : Direct.UserMap.LayoutWords x.ram) (tree : UserState.Tree x.ram i)
    (back : UserRun.SlotBacked x.ram i) (slot : i ≠ 0) :
    ∃ n, 0 < n ∧ CopyTrackX w n y (Copied x s ret) :=
  StackCopy.UserCopy.Str.copiedTameX call st target caller buf layout tree back
    (fun _ => slot) (fun _ h hs => PhysKeep.stack_off hs h) (pathOff buf)

theorem copyKept (hit : Assembly.Slice.TameKernel PhysKeep (fun _ _ => False) w e sig k a b o) :
    CopyTick w e sig k a b o := by
  obtain ⟨⟨trace,⟨live,avoid⟩,skip,mx⟩,control⟩ := hit
  exact ⟨⟨trace,⟨live,fun q v mem hp => avoid q v mem (.inl (.inl hp))⟩,skip,mx⟩,control⟩

theorem walkKept (hit : WalkTickX w e sig k a b o) : WalkTick w e sig k a b o := by
  exact ⟨hit.1.1.mono fun _ hp => .inl hp,hit.1.2⟩

theorem walkPlanX (handler : KernelHandler w e sig)
    (span : Span e sig (CopyTick w e sig) k a j b)
    (rd : HighCert.Ready w e b) (ks : KernelState b) (keep : SlotModel.Kept a b)
    (data : SlotModel.DataKept a b) (hb : restricted w b.cpu.external)
    (copy : Copied (view a) s ret y) (same : Matches y (view b))
    (st : Stack s) (caller : (view a).regs[7] = proc lm i) (buf : Buffer (view a).regs[2])
    (name : NameBuf (view a).regs[9])
    (sep : Separate (view a).regs[2] 256 (view a).regs[9] 61) (out : Outputs (view a) s)
    (low : ret.toNat < 2^30) (cwdOk : (Resolve.cwd (view a).ram i).toNat < 256)
    (parents : ∀ p, p < 256 → (inoParent (view a).ram p).toNat < 256) :
    ∃ m, Resume.PlanCost e sig (WalkTickX w e sig) m j b (CallResult w e sig k a s ret) := by
  obtain ⟨m,walk⟩ := Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Resolve.Copied.resolve
    copy st buf name sep out low caller cwdOk parents
  have tail := Registry.PC.Avoid.followOther (i := j) (P := Widen Registry.PC.Journal.kept)
    (Widen.input fun _ => Registry.PC.Journal.kept_input) handler rd.toReady ks walk same
  refine ⟨m,tail.history.weaken ?_⟩
  rintro l c ⟨path,_,ready',seg',keep',data',_,post⟩
  have old := path.map (Q := WalkTick w e sig) fun _ _ _ _ _ hit => walkKept hit
  exact ⟨ready',seg',keep.trans keep',data.trans data',walkRestricted old hb,post,j,b,span,old⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
