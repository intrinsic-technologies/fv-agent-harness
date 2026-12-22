import Kernel.Proofs.ProcRecoveryLoadStackKept
import Kernel.Proofs.RoleLoaderMapLoop

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open UserMap RoleLoader HighCert
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def RetainedLoop (i : Fin 16) (s info : Addr) (m : Ram) (k : Nat) (y : View) :=
  StackLoop i s info m k y ∧ StackKept i m y.ram

variable {w : InitialWorld} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {i : Fin 16} {s info : Addr} {m : Ram} {k : Nat} {x : View}

theorem keptFirst (hw : valid w) (low : 0x123fe40 ≤ s.toNat) (stack : CommitStack s)
    (pc : x.pc = 0x2016fd) (ok : x.regs[0] = 0) (regs : StackRegs i s x)
    (arg : x.regs[14] = info) (input : StackInput i 0 x.ram) (log : StackLog i J) :
    PublicTrack w D J 2122 x (RetainedLoop i s info x.ram 1) := by
  refine (PublicTrack.ofDirect (first_page_call pc ok regs arg stack)).bind (k := 2114) ?_
  rintro y ⟨call,base,mem⟩
  have a : MapState i s info x.ram 0 y.ram := by
    rw [mem]
    exact (input.save stack info).write stack (j := 8) (.inl rfl) 0x201722
  have saved : StackKept i x.ram y.ram := by
    rw [mem]
    exact (StackKept.write i stack (j := 24) (by decide) x.ram info).trans
      (StackKept.write i stack (j := 8) (by decide) _ 0x201722)
  refine (call.map hw a low stack (by decide) (by decide) log).bind (k := 6) ?_
  rintro z ⟨out,next⟩
  have addr := (out.regs 14 (by decide) (by decide)).trans base
  have c := call.caller low stack (by decide) a.layout a.tree a.back (by decide)
  have keep := saved.trans (StackKept.page c (by decide) out)
  apply PublicTrack.ofDirect
  refine (first_page_back out.pc out.result (call.restore out) addr stack).weaken ?_
  rintro u ⟨reg,word⟩
  refine ⟨⟨reg,?_⟩,?_⟩ <;> rw [word]
  · exact next.write stack (j := 32) (.inr rfl) (stackPage 0)
  · exact keep.trans (StackKept.write i stack (j := 32) (by decide) z.ram (stackPage 0))

theorem keptStep (hw : valid w) (low : 0x123fe40 ≤ s.toNat) (stack : CommitStack s)
    (log : StackLog i J) (hk : k < 256) (h : RetainedLoop i s info m k x) :
    PublicTrack w D J 2117 x (RetainedLoop i s info m (k+1)) := by
  obtain ⟨⟨loop,state⟩,kept⟩ := h
  refine (PublicTrack.ofDirect (loop.call hk stack)).bind (k := 2111) ?_
  rintro y ⟨call,cursor,limit,mem⟩
  have a : MapState i s info m k y.ram := by
    rw [mem]
    exact state.write stack (j := 8) (.inl rfl) 0x201757
  have saved : StackKept i m y.ram := by
    rw [mem]
    exact kept.trans (StackKept.write i stack (j := 8) (by decide) x.ram 0x201757)
  refine (call.map hw a low stack (by decide) hk log).bind (k := 3) ?_
  rintro z ⟨out,next⟩
  have idx := (out.regs 13 (by decide) (by decide)).trans cursor
  have top := (out.regs 14 (by decide) (by decide)).trans limit
  have c := call.caller low stack (by decide) a.layout a.tree a.back hk
  apply PublicTrack.ofDirect
  refine (page_back out.pc out.result (call.restore out) idx top).weaken ?_
  rintro u ⟨reg,ram⟩
  exact ⟨⟨reg,ram.symm ▸ next⟩,ram.symm ▸ saved.trans (StackKept.page c hk out)⟩

theorem mapStackKept (hw : valid w) (low : 0x123fe40 ≤ s.toNat) (stack : CommitStack s)
    (pc : x.pc = 0x2016fd) (ok : x.regs[0] = 0) (regs : StackRegs i s x)
    (arg : x.regs[14] = info) (input : StackInput i 0 x.ram) (log : StackLog i J) :
    PublicTrack w D J stackCost x (fun t => StackMapped i s info x t ∧
      StackKept i x.ram t.ram) := by
  unfold stackCost
  refine (keptFirst hw low stack pc ok regs arg input log).bind fun _ start => ?_
  refine (PublicTrack.iterate (i := 1) (limit := 256) (cost := 2117) (RetainedLoop i s info x.ram)
    (fun hk => keptStep hw low stack log hk) 255 (by decide) start).bind fun _ last => ?_
  apply PublicTrack.ofDirect
  refine last.1.1.exit.weaken ?_
  rintro y ⟨ip,r,ram⟩
  exact ⟨⟨ip,r,ram.symm ▸ last.1.2⟩,ram.symm ▸ last.2⟩

end Kernel.Proofs.Direct.ProcRecovery.Load
