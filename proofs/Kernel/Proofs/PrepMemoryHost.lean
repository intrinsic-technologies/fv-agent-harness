import Kernel.Proofs.PrepMemoryHostArgs

namespace Kernel.Proofs.Direct.PrepMemory
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {x y : View} {m r : Ram}
variable {a d : Addr} {n : Nat}

theorem copyKey_pad (m : Ram) (a : Addr) (n : Nat) :
    ramWriteZeros (ramWriteBytes m 0x100000000 (ramReadBytes m a n))
      (0x100000000 + BitVec.ofNat 64 n) (keyPad n) = copyKey m a n := by
  unfold copyKey
  dsimp only
  rw [BitVec.ofNat_add]
  rfl

abbrev HostPost (w : InitialWorld) (l : Loader) (e : PlatformEnv) (m : Ram) (y : View) :=
  y.pc = 0x20ac2c ∧ Files w l e (consumeKey l w m) y ∧ KeySaved w y.ram

theorem scrub_host (src : LoaderSpan.Module l w m 2 (source l 2) (w.payload 3))
    (ip : x.pc = 0x20ac1e) (len : x.regs[13] = bump (w.payload 3).size)
    (h : Files w l e (copyKey m (source l 2) (w.payload 3).size) x) (stack : HostStack w l x.ram) :
    PrepCert.Cert w l (3+(Fill.cost (w.payload 3).size+1)) x (HostPost w l e m) := by
  refine (scrub_key_args ip len h stack).bind fun _ scrub => ?_
  obtain ⟨args,g,key⟩ := scrub
  apply (args.run ip20ac27 g.bank (.source g.bank src.lo src.safe
    (fun _ hp => ⟨_,src.source,hp⟩))).weaken
  intro y done
  have out := source_out src.safe
  exact ⟨done.pc,g.clean done src.fits out,
    key.frame (top_of_live (clean_stack done.image src.fits out))⟩

def padCost (n : Nat) : Nat := 6 + ((Fill.cost (keyPad n)+1) + (3+(Fill.cost n+1)))

theorem pad_host (hw : valid w)
    (src : LoaderSpan.Module l w m 2 (source l 2) (w.payload 3))
    (ip : x.pc = 0x20ac06) (ptr : x.regs[12] = 0xffff800100000000)
    (len : x.regs[13] = bump (w.payload 3).size)
    (h : Files w l e (ramWriteBytes m 0x100000000
      (ramReadBytes m (source l 2) (w.payload 3).size)) x)
    (stack : HostStack w l x.ram) (high : HighBank x.ram) :
    PrepCert.Cert w l (padCost (w.payload 3).size) x (HostPost w l e m) := by
  unfold padCost
  refine (pad_args ip ptr len h stack high).bind fun _ out => ?_
  obtain ⟨args,sz,g,s,hi⟩ := out
  have t := PrepRam.pad_target hw (PrepRam.pool_backed hi)
  refine (args.run ip20ac19 g.bank (.pool t)).bind fun _ done => ?_
  have above := Nat.le_trans (by decide : 0x1240000 ≤ 2^32) t.path.lo
  have fit := t.path.safe.1
  have after := g.clean done fit (.inr above)
  rw [copyKey_pad] at after
  exact scrub_host src done.pc ((done.regs 13 (by decide) (by decide)).trans sz)
    after (s.frame (top_of_live (clean_stack done.image fit (.inr above))))

def hostCopyCost (n : Nat) : Nat := 7 + (2 + (3 + ((1+PrepCopy.Bus.cost n) + padCost n)))

theorem host_copy (hw : valid w) (loader : l.Valid w e m)
    (base : WordAt m 0x20d000 0x100000000) (high : HighBank m) (ne : (w.payload 3).size ≠ 0)
    (ip : x.pc = 0x20abcb) (h : Files w l e m x) (key : KeySaved w x.ram) :
    PrepCert.Cert w l (hostCopyCost (w.payload 3).size) x (HostPost w l e m) := by
  obtain ⟨a,file⟩ := LoaderSpan.host loader
  have src : LoaderSpan.Module l w m 2 (source l 2) (w.payload 3) := by
    rw [source_eq file]
    exact file
  unfold hostCopyCost
  refine (pool_address base ip h key).bind fun _ pool => ?_
  obtain ⟨pc,ptr,f,k⟩ := pool
  refine (host_source ne pc ptr f k).bind fun _ sourceArgs => ?_
  obtain ⟨pc,ptr,arg,f,stack⟩ := sourceArgs
  refine (host_args hw high src pc ptr arg f stack).bind fun _ args => ?_
  obtain ⟨call,ptr,len,g,s⟩ := args
  refine (PrepCopy.callHost hw src call).bind fun _ done => ?_
  refine pad_host hw src done.pc ((done.regs 12 (by decide) (by decide)).trans ptr)
    ((done.regs 13 (by decide) (by decide)).trans len)
    (g.move done src.safe (.inr (by decide))) (s.frame (done.frame.mono ?_))
    (done.backed (g.high high))
  intro p hp
  unfold topFrame Window at hp
  unfold Window
  simp only [BitVec.reduceToNat]
  omega

def hostCost (w : InitialWorld) : Nat :=
  4 + (if (w.payload 3).size = 0 then 0 else hostCopyCost (w.payload 3).size)

theorem host_run (hw : valid w) (loader : l.Valid w e m)
    (base : WordAt m 0x20d000 0x100000000) (high : HighBank m)
    (ip : x.pc = 0x20abbf) (h : Files w l e m x) :
    PrepCert.Cert w l (hostCost w) x (HostPost w l e m) := by
  unfold hostCost
  refine (host_branch hw ip h).bind fun _ branch => ?_
  obtain ⟨pc,f,key⟩ := branch
  by_cases eq : (w.payload 3).size = 0
  · rw [ite_eq_left eq] at pc ⊢
    have empty : consumeKey l w m = m := by
      unfold consumeKey
      dsimp only
      rw [eq,copyKey_empty]
      rfl
    refine .done ⟨pc,?_,key⟩
    rw [empty]
    exact f
  · rw [ite_eq_right eq] at pc ⊢
    exact host_copy hw loader base high eq pc f key

def filesCost (w : InitialWorld) (l : Loader) := hostCost w + (workspaceCost + tailCost w l)

theorem files_run (hw : valid w) (loader : l.Valid w e m)
    (base : WordAt m 0x20d000 0x100000000) (high : HighBank m)
    (ip : x.pc = 0x20abbf) (h : Files w l e m x) :
    PrepCert.Cert w l (filesCost w l) x (Written w l e m) := by
  unfold filesCost
  refine (host_run hw loader base high ip h).bind fun _ post => ?_
  refine (clear_to_roles post.1 post.2.1 post.2.2).bind fun _ roles => ?_
  exact tail_run hw loader roles

end Kernel.Proofs.Direct.PrepMemory
